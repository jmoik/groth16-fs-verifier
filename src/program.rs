//! Lazy-reduction straight-line programs over the BN254 base field.
//!
//! A [`Program`] is a sequence of sums of products over values on the stack.
//! Each sum is formed on unreduced big numbers and reduced at most once, with a
//! literal `<p> OP_MOD`. Script numbers are unsigned and `OP_SUB` fails on
//! underflow, so a sum with negative terms starts from a multiple of `p` that is
//! at least the bound of everything it subtracts; every intermediate value is
//! then nonnegative and congruent to the intended field element.
//!
//! The stack code is not made here. [`Program::listing`] writes the program as
//! `gsr schedule` reads it, one opcode per operation, and the stack code that
//! `tools/schedule.py` finds for it with `gsr schedule` is kept in `schedules/`
//! and read back with [`assemble`].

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
    /// Names for the listing; unnamed values are `v<n>`.
    names: Vec<Option<String>>,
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
        len => panic!("constant of {len} bytes is too long for one push"),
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

    /// Name values for the listing, by names separated by spaces.
    pub(crate) fn name(&mut self, values: &[V], names: &str) {
        let names: Vec<&str> = names.split_whitespace().collect();
        assert_eq!(values.len(), names.len());
        for (value, name) in values.iter().zip(names) {
            self.names[value.0].get_or_insert_with(|| name.to_string());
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
                names: vec![None; bounds.len()],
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

    /// Every value modulo `p` for the given inputs: what the script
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
        self.names.push(None);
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
            names: self.names[..self.inputs].to_vec(),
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

    /// The program as `gsr schedule` reads it: `in` and `out`, then one line
    /// per opcode, `result = operands : instructions`, with the constant an
    /// opcode takes among its instructions. Inputs that are neither read nor
    /// moved are left out at the bottom.
    pub(crate) fn listing(&self, outputs: &[V]) -> String {
        let program = self.without_single_use_reductions(outputs);
        let mut names: Vec<String> =
            (0..program.bounds.len()).map(|i| self.names[i].clone().unwrap_or(format!("v{i}"))).collect();
        let number = |c: &BigUint| {
            if *c <= BigUint::from(16u32) {
                c.to_string()
            } else {
                format!("0x{}", field::item(c).iter().map(|b| format!("{b:02x}")).collect::<String>())
            }
        };
        let scale = |factor: u64| match factor {
            1 => String::new(),
            2 => "2MUL".to_string(),
            _ => format!("{factor} MUL"),
        };
        let mut lines: Vec<String> = Vec::new();
        for op in &program.ops {
            let out = names[op.out.0].clone();
            let load = |term: &Term| match term {
                Term::Mul(a, b) if a == b => (names[a.0].clone(), "DUP MUL".to_string()),
                Term::Mul(a, b) => (format!("{} {}", names[a.0], names[b.0]), "MUL".to_string()),
                Term::Lin(a) => (names[a.0].clone(), String::new()),
                Term::MulConst(a, c) => (names[a.0].clone(), format!("{} MUL", number(c))),
                Term::Const(c) => (String::new(), number(c)),
            };
            // (result, operands, instructions); the last gives the sum
            let mut steps: Vec<(String, String, String)> = Vec::new();
            let mut emit = |operands: String, code: String| {
                let result = format!("{out}_{}", steps.len() + 1);
                steps.push((result.clone(), operands, code));
                result
            };
            let mut groups: BTreeMap<(bool, u64), Vec<&Term>> = BTreeMap::new();
            for (coef, term) in &op.terms {
                groups.entry((*coef < 0, coef.unsigned_abs() / op.scale)).or_default().push(term);
            }
            let mut bias = (!op.bias.is_zero()).then(|| number(&op.bias));
            let mut acc: Option<String> = None;
            // The positive terms of multiplier 1 come first, as the bias starts them.
            for ((negative, factor), terms) in groups {
                let combine = if negative { "SUB" } else { "ADD" };
                // The group's sum, scaled: a term of multiplier 1 enters directly.
                let mut item: Option<String> = None;
                for term in terms {
                    let (operands, code) = load(term);
                    if factor == 1 && !negative && acc.is_none() {
                        let code = format!("{code} {}", bias.take().map(|b| b + " ADD").unwrap_or_default());
                        let code = code.trim().to_string();
                        acc = Some(if code.is_empty() { operands } else { emit(operands, code) });
                        continue;
                    }
                    let value = if code.is_empty() { operands } else { emit(operands, code) };
                    if factor == 1 {
                        let sum = acc.take().unwrap_or_else(|| emit(String::new(), bias.take().expect("a bias")));
                        acc = Some(emit(format!("{sum} {value}"), combine.to_string()));
                    } else {
                        item = Some(match item.take() {
                            None => value,
                            Some(sum) => emit(format!("{sum} {value}"), "ADD".to_string()),
                        });
                    }
                }
                if let Some(sum) = item {
                    let scaled = emit(sum, scale(factor));
                    if acc.is_none() && (negative || bias.is_some()) {
                        acc = Some(emit(String::new(), bias.take().expect("a bias")));
                    }
                    acc = Some(match acc.take() {
                        None => scaled,
                        Some(sum) => emit(format!("{sum} {scaled}"), combine.to_string()),
                    });
                }
            }
            let mut tail = scale(op.scale);
            if op.reduce {
                tail = format!("{tail} {} MOD", number(&modulus())).trim().to_string();
            }
            match steps.last_mut() {
                Some(last) if acc.as_ref() == Some(&last.0) => {
                    last.2 = format!("{} {tail}", last.2).trim().to_string();
                    last.0 = out;
                }
                _ if tail.is_empty() => {
                    // a copy: the same value under another name
                    names[op.out.0] = acc.expect("a term");
                    continue;
                }
                _ => steps.push((out, acc.expect("a term"), tail)),
            }
            for (result, operands, code) in steps {
                lines.push(format!("{result} = {operands} : {code}"));
            }
        }
        let uses = program.uses();
        let untouched = (0..program.inputs.min(outputs.len()))
            .take_while(|&k| outputs[k] == V(k) && uses[k] == 0)
            .count();
        let list = |values: &mut dyn Iterator<Item = V>| values.map(|v| names[v.0].clone()).collect::<Vec<_>>().join(" ");
        format!(
            "in {}\nout {}\n{}\n",
            list(&mut (untouched..program.inputs).map(V)),
            list(&mut outputs[untouched..].iter().copied()),
            lines.join("\n")
        )
    }
}

/// The script of a schedule as `gsr schedule --asm` writes it: opcode names,
/// decimal numbers and `0x…` data, each pushed as written.
pub(crate) fn assemble(text: &str) -> Vec<u8> {
    let mut out = Vec::new();
    for word in text.split_whitespace() {
        if let Some(hex) = word.strip_prefix("0x") {
            let data: Vec<u8> = (0..hex.len()).step_by(2).map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap()).collect();
            push_number(&mut out, &BigUint::from_bytes_le(&data));
        } else if let Ok(n) = word.parse::<u64>() {
            push_number(&mut out, &BigUint::from(n));
        } else {
            out.push(opcode(word).unwrap_or_else(|| panic!("unknown opcode {word}")));
        }
    }
    out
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
