//! device-testing-25: prints the verifier's decision, `1` or `0`, for every case of a packed
//! corpus (see `cross/pack_cases.py`). The crate is built without features, as the
//! allocation-free verifier. The scheduled job compares the output under QEMU PowerPC (32-bit,
//! big-endian) with the host's.
use std::{env, fs};

fn field<'a>(input: &mut &'a [u8]) -> &'a [u8] {
    let (size, rest) = input.split_at(4);
    let len = u32::from_be_bytes(size.try_into().unwrap()) as usize;
    let (value, rest) = rest.split_at(len);
    *input = rest;
    value
}

fn main() {
    let data = fs::read(env::args_os().nth(1).expect("usage: decide CORPUS")).unwrap();
    let mut input = data.as_slice();
    let mut decisions = String::new();
    while !input.is_empty() {
        let (key, message, signature) = (field(&mut input), field(&mut input), field(&mut input));
        decisions.push(if zpq_blake2_160::verify(key, message, signature) {
            '1'
        } else {
            '0'
        });
    }
    println!("{decisions}");
}
