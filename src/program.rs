//! Lazy-reduction straight-line programs over the BN254 base field.
//!
//! A [`Program`] is a sequence of sums of products over values on the stack.
//! Each sum is formed on unreduced big numbers and reduced at most once, with a
//! literal `<p> OP_MOD`. Script numbers are unsigned and `OP_SUB` fails on
//! underflow, so a sum with negative terms starts from a multiple of `p` that is
//! at least the bound of everything it subtracts; every intermediate value is
//! then nonnegative and congruent to the intended field element.
//!
//! The compiler tracks the stack symbolically. A value's last use moves it
//! (`OP_SWAP`, `OP_ROT`, `OP_ROLL`) instead of copying it, and the program ends
//! with exactly its outputs, in order, where its inputs were.

use std::collections::BTreeMap;

use num_bigint::BigUint;
use num_traits::Zero;

use crate::field::{self, p as modulus};
use crate::opcodes::*;

/// A value of a [`Program`]: an input or the result of a sum.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct V(pub(crate) usize);

#[derive(Clone, Debug)]
pub(crate) enum Term {
    /// The product of two values (the same value twice squares it).
    Mul(V, V),
    /// A value itself.
    Lin(V),
    /// The product of a value and a constant.
    MulConst(V, BigUint),
    /// A constant.
    Const(BigUint),
}

#[derive(Clone, Debug)]
struct Sop {
    out: V,
    terms: Vec<(i64, Term)>,
    reduce: bool,
    /// Keep the reduction even when the value is used once.
    pinned: bool,
    bias: BigUint,
    /// The common factor of the coefficients, applied once after the sum.
    scale: u64,
}

/// A straight-line program over field elements held as stack items.
pub(crate) struct Program {
    inputs: usize,
    bounds: Vec<BigUint>,
    /// Lower bounds: an unreduced sum is at least its bias plus its positive
    /// terms' floors minus its negative terms' bounds.
    floors: Vec<BigUint>,
    ops: Vec<Sop>,
}

/// Push a canonical unsigned little-endian number with the shortest encoding.
pub(crate) fn push_number(out: &mut Vec<u8>, value: &BigUint) {
    let bytes = field::item(value);
    match bytes.len() {
        0 => out.push(OP_0),
        1 if (1..=16).contains(&bytes[0]) => out.push(0x50 + bytes[0]),
        len @ 1..=75 => {
            out.push(len as u8);
            out.extend(&bytes);
        }
        len @ 76..=255 => {
            out.push(0x4c);
            out.push(len as u8);
            out.extend(&bytes);
        }
        len => panic!("constant of {len} bytes is too long for this compiler"),
    }
}

pub(crate) fn push_index(out: &mut Vec<u8>, value: usize) {
    push_number(out, &BigUint::from(value));
}

impl Program {
    fn bound(&self, value: V) -> &BigUint {
        &self.bounds[value.0]
    }

    fn term_floor(&self, term: &Term) -> BigUint {
        match term {
            Term::Mul(a, b) => &self.floors[a.0] * &self.floors[b.0],
            Term::Lin(a) => self.floors[a.0].clone(),
            Term::MulConst(a, c) => &self.floors[a.0] * c,
            Term::Const(c) => c.clone(),
        }
    }

    /// Declare that input `value` is at least `floor`.
    pub(crate) fn set_floor(&mut self, value: V, floor: BigUint) {
        assert!(value.0 < self.inputs);
        self.floors[value.0] = floor;
    }

    fn term_bound(&self, term: &Term) -> BigUint {
        match term {
            Term::Mul(a, b) => self.bound(*a) * self.bound(*b),
            Term::Lin(a) => self.bound(*a).clone(),
            Term::MulConst(a, c) => self.bound(*a) * c,
            Term::Const(c) => c.clone(),
        }
    }

    /// A program whose inputs, deepest first, are bounded by `bounds`.
    /// An input above its bound can only make a subtraction fail, never
    /// produce a wrong result.
    pub(crate) fn with_bounds(bounds: Vec<BigUint>) -> (Self, Vec<V>) {
        let inputs = bounds.len();
        (
            Self {
                inputs,
                floors: vec![BigUint::zero(); bounds.len()],
                bounds,
                ops: Vec::new(),
            },
            (0..inputs).map(V).collect(),
        )
    }

    /// [`Program::sop`] reduced below `p` even when the value is used once.
    pub(crate) fn sop_pinned(&mut self, terms: Vec<(i64, Term)>) -> V {
        let out = self.sop(terms, true);
        self.ops.last_mut().unwrap().pinned = true;
        out
    }

    /// Every value modulo `p` for the given inputs: what the compiled script
    /// computes, up to the multiples of `p` it leaves in unreduced values.
    pub(crate) fn eval(&self, inputs: &[BigUint]) -> Vec<BigUint> {
        assert_eq!(inputs.len(), self.inputs);
        let p = modulus();
        let mut values: Vec<BigUint> = inputs.iter().map(|value| value % &p).collect();
        for op in &self.ops {
            let mut acc = BigUint::zero();
            for (coef, term) in &op.terms {
                let value = match term {
                    Term::Mul(a, b) => &values[a.0] * &values[b.0],
                    Term::Lin(a) => values[a.0].clone(),
                    Term::MulConst(a, c) => &values[a.0] * c,
                    Term::Const(c) => c.clone(),
                } % &p;
                let scaled = value * BigUint::from(coef.unsigned_abs()) % &p;
                if *coef > 0 {
                    acc += scaled;
                } else {
                    acc += &p - scaled;
                }
            }
            values.push(acc % &p);
        }
        values
    }

    /// `Σ coef·term`, reduced below `p` when `reduce` is set.
    pub(crate) fn sop(&mut self, terms: Vec<(i64, Term)>, reduce: bool) -> V {
        assert!(!terms.is_empty(), "empty sum");
        assert!(terms.iter().all(|(coef, _)| *coef != 0));
        let scale = terms.iter().fold(0u64, |g, (coef, _)| gcd(g, coef.unsigned_abs()));
        let (bias, bound, floor) = self.bias_and_bound(&terms, scale, reduce);
        let out = V(self.bounds.len());
        self.bounds.push(bound);
        self.floors.push(floor);
        self.ops.push(Sop {
            out,
            terms,
            reduce,
            pinned: false,
            bias,
            scale,
        });
        out
    }

    fn bias_and_bound(&self, terms: &[(i64, Term)], scale: u64, reduce: bool) -> (BigUint, BigUint, BigUint) {
        let p = modulus();
        let mut positive = BigUint::zero();
        let mut negative = BigUint::zero();
        let mut floor = BigUint::zero();
        for (coef, term) in terms {
            let factor = BigUint::from(coef.unsigned_abs() / scale);
            let scaled = self.term_bound(term) * &factor;
            if *coef > 0 {
                positive += scaled;
                floor += self.term_floor(term) * factor;
            } else {
                negative += scaled;
            }
        }
        let need = if negative > floor { &negative - &floor } else { BigUint::zero() };
        // The smallest of a few fixed multiples of p that covers the
        // negative terms, so that sums share their bias constants.
        let bias = if need.is_zero() {
            BigUint::zero()
        } else {
            let top = |bits: u32| (BigUint::from(1u32) << bits) / &p * &p;
            [p.clone(), &p * 2u32, top(510), top(766)]
                .into_iter()
                .find(|bias| *bias >= need)
                .expect("a bias covers the negative terms")
        };
        let bound = if reduce { &p - 1u32 } else { (&bias + &positive) * scale };
        let floor = if reduce { BigUint::zero() } else { (&bias + floor - negative) * scale };
        (bias, bound, floor)
    }

    /// The same program with the reduction of every value that is used once,
    /// and is not an output, left to that one use: its consumer sums it
    /// unreduced, which saves a `<p> OP_MOD` for a slightly larger operand.
    fn without_single_use_reductions(&self, outputs: &[V]) -> Program {
        let mut uses = self.uses();
        for output in outputs {
            uses[output.0] = usize::MAX;
        }
        let mut program = Program {
            inputs: self.inputs,
            bounds: self.bounds[..self.inputs].to_vec(),
            floors: self.floors[..self.inputs].to_vec(),
            ops: Vec::with_capacity(self.ops.len()),
        };
        for op in &self.ops {
            let reduce = op.reduce && (op.pinned || uses[op.out.0] != 1);
            let out = program.sop(op.terms.clone(), reduce);
            program.ops.last_mut().unwrap().pinned = op.pinned;
            assert_eq!(out, op.out);
        }
        program
    }

    /// How often each value is used by the program's sums.
    fn uses(&self) -> Vec<usize> {
        let mut uses = vec![0usize; self.bounds.len()];
        for op in &self.ops {
            for (_, term) in &op.terms {
                match term {
                    Term::Mul(a, b) => {
                        uses[a.0] += 1;
                        uses[b.0] += 1;
                    }
                    Term::Lin(a) | Term::MulConst(a, _) => uses[a.0] += 1,
                    Term::Const(_) => {}
                }
            }
        }
        uses
    }

    /// Compile the program so that it ends with `outputs`, deepest first, in
    /// place of its inputs. If no dead value is left, inputs that are also
    /// outputs stay where they are and only the outputs that are out of order
    /// are rolled to the top; otherwise the outputs are parked on the altstack
    /// while everything else is dropped.
    pub(crate) fn compile(&self, outputs: &[V]) -> Vec<u8> {
        let program = self.without_single_use_reductions(outputs);
        let mut compiler = Compiler::new(&program, outputs);
        for op in &program.ops {
            compiler.sop(op);
        }
        compiler.arrange_in_place();
        compiler.out
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Slot {
    Val(V),
    Tmp,
}

struct Compiler<'a> {
    outputs: &'a [V],
    uses_left: Vec<usize>,
    stack: Vec<Slot>,
    out: Vec<u8>,
    /// `(opcode, depth, end)` of the last `<depth> OP_PICK/OP_ROLL` emitted.
    last: Option<(u8, usize, usize)>,
}

impl<'a> Compiler<'a> {
    fn new(program: &'a Program, outputs: &'a [V]) -> Self {
        let mut uses_left = program.uses();
        for output in outputs {
            // Outputs stay in place until the final arrangement.
            uses_left[output.0] = usize::MAX / 2;
        }
        Self {
            outputs,
            uses_left,
            stack: (0..program.inputs).map(|i| Slot::Val(V(i))).collect(),
            out: Vec::new(),
            last: None,
        }
    }

    fn depth(&self, value: V) -> usize {
        let position = self
            .stack
            .iter()
            .rposition(|slot| *slot == Slot::Val(value))
            .unwrap_or_else(|| panic!("value {value:?} is not on the stack"));
        self.stack.len() - 1 - position
    }

    /// `<depth> opcode`, where `3 PICK 3 PICK` becomes `OP_2OVER` and
    /// `5 ROLL 5 ROLL` becomes `OP_2ROT`.
    fn indexed(&mut self, opcode: u8, depth: usize) {
        let pair = match (opcode, depth) {
            (OP_PICK, 3) => Some(OP_2OVER),
            (OP_ROLL, 5) => Some(OP_2ROT),
            _ => None,
        };
        if let Some(pair) = pair {
            if self.last == Some((opcode, depth, self.out.len())) {
                self.out.truncate(self.out.len() - 2);
                self.out.push(pair);
                self.last = None;
                return;
            }
        }
        push_index(&mut self.out, depth);
        self.out.push(opcode);
        self.last = Some((opcode, depth, self.out.len()));
    }

    /// Move the item at `depth` to the top.
    fn move_to_top(&mut self, depth: usize) {
        match depth {
            0 => {}
            1 => self.out.push(OP_SWAP),
            2 => self.out.push(OP_ROT),
            _ => self.indexed(OP_ROLL, depth),
        }
        let position = self.stack.len() - 1 - depth;
        let slot = self.stack.remove(position);
        self.stack.push(slot);
    }

    /// Bring `value` to the top as a temporary, consuming `uses` of its uses:
    /// a move when they are the last, a copy otherwise.
    fn fetch(&mut self, value: V, uses: usize) {
        let depth = self.depth(value);
        assert!(self.uses_left[value.0] >= uses, "value {value:?} overused");
        self.uses_left[value.0] -= uses;
        if self.uses_left[value.0] == 0 {
            self.move_to_top(depth);
            *self.stack.last_mut().unwrap() = Slot::Tmp;
        } else {
            match depth {
                0 => self.out.push(OP_DUP),
                1 => self.out.push(OP_OVER),
                _ => self.indexed(OP_PICK, depth),
            }
            self.stack.push(Slot::Tmp);
        }
    }

    fn push_const(&mut self, value: &BigUint) {
        push_number(&mut self.out, value);
        self.stack.push(Slot::Tmp);
    }

    fn binary(&mut self, opcode: u8) {
        self.out.push(opcode);
        let b = self.stack.pop().unwrap();
        let a = self.stack.pop().unwrap();
        assert_eq!(
            (a, b),
            (Slot::Tmp, Slot::Tmp),
            "binary operator needs two temporaries"
        );
        self.stack.push(Slot::Tmp);
    }

    /// Push one term's value.
    fn term(&mut self, term: &Term) {
        match term {
            Term::Mul(a, b) if a == b => {
                self.fetch(*a, 2);
                self.out.push(OP_DUP);
                self.stack.push(Slot::Tmp);
                self.binary(OP_MUL);
            }
            Term::Mul(a, b) => {
                self.fetch(*a, 1);
                self.fetch(*b, 1);
                self.binary(OP_MUL);
            }
            Term::Lin(a) => self.fetch(*a, 1),
            Term::MulConst(a, c) => {
                self.fetch(*a, 1);
                self.push_const(c);
                self.binary(OP_MUL);
            }
            Term::Const(c) => self.push_const(c),
        }
    }

    fn scale(&mut self, factor: u64) {
        match factor {
            1 => {}
            2 => self.out.push(OP_2MUL),
            _ => {
                self.push_const(&BigUint::from(factor));
                self.binary(OP_MUL);
            }
        }
    }

    fn sop(&mut self, op: &Sop) {
        // Group terms by sign and multiplier, so each multiplier is applied once.
        let mut groups: BTreeMap<(bool, u64), Vec<&Term>> = BTreeMap::new();
        for (coef, term) in &op.terms {
            groups
                .entry((*coef < 0, coef.unsigned_abs() / op.scale))
                .or_default()
                .push(term);
        }
        let mut have_acc = false;
        if !op.bias.is_zero() {
            self.push_const(&op.bias);
            have_acc = true;
        }
        // Positive terms with multiplier 1 accumulate directly.
        if let Some(terms) = groups.get(&(false, 1)) {
            for term in terms {
                self.term(term);
                if have_acc {
                    self.binary(OP_ADD);
                }
                have_acc = true;
            }
        }
        for (&(negative, factor), terms) in &groups {
            if (negative, factor) == (false, 1) {
                continue;
            }
            if negative && factor == 1 {
                for term in terms {
                    self.term(term);
                    self.binary(OP_SUB);
                }
                continue;
            }
            for (index, term) in terms.iter().enumerate() {
                self.term(term);
                if index > 0 {
                    self.binary(OP_ADD);
                }
            }
            self.scale(factor);
            if negative {
                assert!(have_acc, "a negative group needs a bias");
                self.binary(OP_SUB);
            } else if have_acc {
                self.binary(OP_ADD);
            }
            have_acc = true;
        }
        self.scale(op.scale);
        if op.reduce {
            self.push_const(&modulus());
            self.binary(OP_MOD);
        }
        *self.stack.last_mut().unwrap() = Slot::Val(op.out);
    }

    /// Arrange the outputs without touching the longest prefix of them that
    /// is already in order on the stack.
    fn arrange_in_place(&mut self) {
        let outputs = self.outputs;
        let dead = self.stack.len() != outputs.len()
            || self
                .stack
                .iter()
                .any(|slot| !matches!(slot, Slot::Val(value) if outputs.contains(value)));
        if dead {
            return self.park_outputs();
        }
        let mut kept = 0;
        for slot in &self.stack {
            if kept < outputs.len() && *slot == Slot::Val(outputs[kept]) {
                kept += 1;
            }
        }
        for output in &outputs[kept..] {
            let depth = self.depth(*output);
            self.move_to_top(depth);
        }
    }

    /// Park the outputs on the altstack, drop everything else, and bring the
    /// outputs back.
    fn park_outputs(&mut self) {
        let outputs = self.outputs;
        for output in outputs.iter().rev() {
            let depth = self.depth(*output);
            self.move_to_top(depth);
            self.out.push(OP_TOALTSTACK);
            self.stack.pop();
        }
        while self.stack.len() >= 2 {
            self.out.push(OP_2DROP);
            self.stack.truncate(self.stack.len() - 2);
        }
        if !self.stack.is_empty() {
            self.out.push(OP_DROP);
            self.stack.pop();
        }
        for output in outputs {
            self.out.push(OP_FROMALTSTACK);
            self.stack.push(Slot::Val(*output));
        }
    }
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// An Fp2 value `(c0, c1)` for `c0 + c1 u`.
pub(crate) type Fp2V = (V, V);

/// The terms of an Fp2 value: real and imaginary part.
pub(crate) type Terms = (Vec<(i64, Term)>, Vec<(i64, Term)>);

/// `coef * x * y` with `u^2 = -1`.
pub(crate) fn fp2_mul(x: Fp2V, y: Fp2V, coef: i64) -> Terms {
    if x == y {
        (
            vec![(coef, Term::Mul(x.0, x.0)), (-coef, Term::Mul(x.1, x.1))],
            vec![(2 * coef, Term::Mul(x.0, x.1))],
        )
    } else {
        (
            vec![(coef, Term::Mul(x.0, y.0)), (-coef, Term::Mul(x.1, y.1))],
            vec![(coef, Term::Mul(x.0, y.1)), (coef, Term::Mul(x.1, y.0))],
        )
    }
}

/// `x * conj(y)`.
pub(crate) fn fp2_mul_conj(x: Fp2V, y: Fp2V) -> Terms {
    (
        vec![(1, Term::Mul(x.0, y.0)), (1, Term::Mul(x.1, y.1))],
        vec![(1, Term::Mul(x.1, y.0)), (-1, Term::Mul(x.0, y.1))],
    )
}

/// `coef * x`.
pub(crate) fn fp2_lin(x: Fp2V, coef: i64) -> Terms {
    (vec![(coef, Term::Lin(x.0))], vec![(coef, Term::Lin(x.1))])
}

pub(crate) fn fp2_sum(program: &mut Program, parts: Vec<Terms>, reduce: bool) -> Fp2V {
    let (mut re, mut im) = (Vec::new(), Vec::new());
    for (r, i) in parts {
        re.extend(r);
        im.extend(i);
    }
    (program.sop(re, reduce), program.sop(im, reduce))
}
