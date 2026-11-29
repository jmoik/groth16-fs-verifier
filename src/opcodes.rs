//! The opcodes the verifier uses.

pub const OP_0: u8 = 0x00;
pub const OP_1: u8 = 0x51;
pub const OP_3: u8 = 0x53;
pub const OP_IF: u8 = 0x63;
pub const OP_ELSE: u8 = 0x67;
pub const OP_ENDIF: u8 = 0x68;
pub const OP_VERIFY: u8 = 0x69;
pub const OP_TOALTSTACK: u8 = 0x6b;
pub const OP_FROMALTSTACK: u8 = 0x6c;
pub const OP_2DROP: u8 = 0x6d;
pub const OP_2OVER: u8 = 0x70;
pub const OP_2ROT: u8 = 0x71;
pub const OP_2SWAP: u8 = 0x72;
pub const OP_DROP: u8 = 0x75;
pub const OP_DUP: u8 = 0x76;
pub const OP_NIP: u8 = 0x77;
pub const OP_OVER: u8 = 0x78;
pub const OP_PICK: u8 = 0x79;
pub const OP_ROLL: u8 = 0x7a;
pub const OP_ROT: u8 = 0x7b;
pub const OP_SWAP: u8 = 0x7c;
pub const OP_TUCK: u8 = 0x7d;
pub const OP_CAT: u8 = 0x7e;
pub const OP_LEFT: u8 = 0x80;
pub const OP_RIGHT: u8 = 0x81;
pub const OP_SIZE: u8 = 0x82;
pub const OP_AND: u8 = 0x84;
pub const OP_EQUAL: u8 = 0x87;
pub const OP_EQUALVERIFY: u8 = 0x88;
pub const OP_1SUB: u8 = 0x8c;
pub const OP_2MUL: u8 = 0x8d;
pub const OP_NOT: u8 = 0x91;
pub const OP_ADD: u8 = 0x93;
pub const OP_SUB: u8 = 0x94;
pub const OP_MUL: u8 = 0x95;
pub const OP_MOD: u8 = 0x97;
pub const OP_LSHIFT: u8 = 0x98;
pub const OP_RSHIFT: u8 = 0x99;
pub const OP_LESSTHAN: u8 = 0x9f;
pub const OP_GREATERTHAN: u8 = 0xa0;
pub const OP_GREATERTHANOREQUAL: u8 = 0xa2;
pub const OP_SHA256: u8 = 0xa8;

/// The opcode of a name as `gsr` writes it, without `OP_`, for the opcodes
/// the schedules use.
pub fn opcode(name: &str) -> Option<u8> {
    Some(match name {
        "TOALTSTACK" => OP_TOALTSTACK,
        "FROMALTSTACK" => OP_FROMALTSTACK,
        "2DROP" => OP_2DROP,
        "2DUP" => 0x6e,
        "3DUP" => 0x6f,
        "2OVER" => OP_2OVER,
        "2ROT" => OP_2ROT,
        "2SWAP" => 0x72,
        "DROP" => OP_DROP,
        "DUP" => OP_DUP,
        "NIP" => OP_NIP,
        "OVER" => OP_OVER,
        "PICK" => OP_PICK,
        "ROLL" => OP_ROLL,
        "ROT" => OP_ROT,
        "SWAP" => OP_SWAP,
        "TUCK" => OP_TUCK,
        "2MUL" => OP_2MUL,
        "ADD" => OP_ADD,
        "SUB" => OP_SUB,
        "MUL" => OP_MUL,
        "MOD" => OP_MOD,
        _ => return None,
    })
}
