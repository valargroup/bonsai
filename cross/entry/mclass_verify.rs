//! device-testing-23: the public verifier as a bare-metal Cortex-M entry point.
#![no_std]
#![no_main]

use core::{panic::PanicInfo, slice};

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    loop {
        core::hint::spin_loop();
    }
}

/// The runner maps these buffers and writes every byte before the call.
///
/// # Safety
///
/// The runner must map `key_len`, `msg_len` and `sig_len` bytes at the three addresses.
#[no_mangle]
pub unsafe extern "C" fn verify_vector(key_len: usize, msg_len: usize, sig_len: usize) -> u32 {
    let key = unsafe { slice::from_raw_parts(0x2000_0000 as *const u8, key_len) };
    let message = unsafe { slice::from_raw_parts(0x2000_1000 as *const u8, msg_len) };
    let signature = unsafe { slice::from_raw_parts(0x2000_2000 as *const u8, sig_len) };
    zpq_blake2_160::verify(key, message, signature) as u32
}
