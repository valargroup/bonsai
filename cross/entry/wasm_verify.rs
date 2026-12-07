//! device-testing-26: the public verifier as a WebAssembly module.
#![no_std]

use core::panic::PanicInfo;

#[panic_handler]
fn panic(_: &PanicInfo<'_>) -> ! {
    core::arch::wasm32::unreachable()
}

/// The single-threaded runner writes each case here before it calls `decide`.
const CAPACITY: usize = 16384;
static mut INPUT: [u8; CAPACITY] = [0; CAPACITY];

#[no_mangle]
pub extern "C" fn input_buffer() -> *mut u8 {
    core::ptr::addr_of_mut!(INPUT).cast()
}

/// Verifies the key, message and signature that lie one after another from `offset`.
#[no_mangle]
pub extern "C" fn decide(offset: usize, key: usize, message: usize, signature: usize) -> bool {
    let bytes = unsafe { &*core::ptr::addr_of!(INPUT) };
    let Some(tail) = bytes.get(offset..) else {
        return false;
    };
    let Some((pk, tail)) = tail.split_at_checked(key) else {
        return false;
    };
    let Some((msg, tail)) = tail.split_at_checked(message) else {
        return false;
    };
    let Some(sig) = tail.get(..signature) else {
        return false;
    };
    zpq_blake2_160::verify(pk, msg, sig)
}
