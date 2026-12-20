//! Generate one synthetic W375 record. No wallet inputs or persistent keys.
mod blake2;
mod scheme;

use std::fs::{File, OpenOptions};
use std::io::{self, Read, Write};
use zeroize::Zeroizing;

fn main() -> io::Result<()> {
    let out = std::env::args_os()
        .nth(1)
        .expect("provide a new output file");
    let mut rng = File::open("/dev/urandom")?;
    let mut secret = Zeroizing::new([0; 2 * scheme::N]);
    let mut public = [0; scheme::N];
    rng.read_exact(&mut secret[..])?;
    rng.read_exact(&mut public)?;
    let record = scheme::fixture::sign(&secret, &public);
    OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(out)?
        .write_all(&record)
}
