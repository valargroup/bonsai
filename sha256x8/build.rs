fn main() {
    println!("cargo:rerun-if-changed=hash.c");
    println!("cargo:rerun-if-changed=vendor/sha256avx.c");
    println!("cargo:rerun-if-changed=vendor/sha256avx.h");
    cc::Build::new()
        .file("hash.c")
        .flag("-mavx2")
        .compile("bonsai_sha256x8");
}
