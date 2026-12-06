//! Public deterministic fixture inputs. Anyone can compute these secrets and sign with them.
fn seed(role: u8, iteration: u32) -> [u8; 20] {
    let counter = iteration.to_le_bytes();
    core::array::from_fn(|i| (role ^ 0xc0) ^ counter[i % 4] ^ (i as u8).wrapping_mul(29))
}

/// The 40-byte secret of fixture key `iteration`: the seeds for roles 5 and 6, in that order.
pub fn secret(iteration: u32) -> [u8; 40] {
    let mut secret = [0; 40];
    secret[..20].copy_from_slice(&seed(5, iteration));
    secret[20..].copy_from_slice(&seed(6, iteration));
    secret
}

pub fn message(iteration: u32) -> [u8; 36] {
    let mut message = [0; 36];
    message[..32].copy_from_slice(b"ZPQ-SHA2-160 fixture message no.");
    message[32..].copy_from_slice(&iteration.to_be_bytes());
    message
}
