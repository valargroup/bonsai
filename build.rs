//! Tells `src/lib.rs` whether the target triple names an ARMv7E-M core, for the guard on the
//! `sha512-m4-asm` feature.
fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rustc-check-cfg=cfg(zpq_armv7em)");
    // Cortex-M4 and M7 implement ARMv7E-M, and Rust names their targets `thumbv7em-*`. Stable
    // Rust exposes no target feature that tells a Cortex-M3 (ARMv7-M, `thumbv7m-*`) apart, so
    // the triple is the only signal a build has.
    if std::env::var("TARGET").is_ok_and(|target| target.starts_with("thumbv7em-")) {
        println!("cargo::rustc-cfg=zpq_armv7em");
    }
}
