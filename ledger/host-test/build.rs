//! Copies the app's source from `ledger/src` and makes the edits that a host build needs. Every
//! other line compiles as it is on the device:
//!
//! 1. `scheme/rounds.S` is the Thumb-2 BLAKE2s round function. The copy is empty, and
//!    `src/rounds.rs` defines `b2s_rounds` in Rust. The emulator jobs and
//!    `host/check_compression.py` test the assembly itself.
//! 2. `main.rs` becomes the module `app`: its crate attributes and its `mod` lines go, because
//!    `src/lib.rs` declares the modules, and the home screen takes the Nano S Plus glyph.
//! 3. `Key::digit_search` takes its counter range from `crate::hooks`, so that a test can make
//!    one search find nothing (zips#45 device-3 and release-15). Without a test that arms it,
//!    the range is `0..=u32::MAX`, as on the device.
//! 4. Each module that has host tests gets a `mod host_tests` line at its end, so the tests
//!    see the module's private items as in-tree unit tests would.
//!
//! An edit that no longer finds its text stops the build, so that a change to the app cannot
//! silently leave a copy that differs from it in another way.
use std::{
    env, fs,
    path::{Path, PathBuf},
};

fn main() {
    let manifest = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let app = manifest.join("../src").canonicalize().unwrap();
    let tests = manifest.join("src").canonicalize().unwrap();
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("firmware");
    println!("cargo::rerun-if-changed={}", app.display());
    println!("cargo::rerun-if-changed=build.rs");

    let read = |name: &str| fs::read_to_string(app.join(name)).unwrap();
    let write = |name: &str, text: &str| {
        let path = out.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    };
    let tests_mod = |cfg: &str, file: &str| {
        format!(
            "\n#[cfg({cfg})]\n#[warn(clippy::all)]\n#[path = {:?}]\npub(crate) mod host_tests;\n",
            tests.join(file)
        )
    };

    for name in [
        "address.rs",
        "fixture.rs",
        "scheme/cache_tag.rs",
        "scheme/lower_cache.rs",
        "scheme/tests.rs",
        "sign/tests.rs",
    ] {
        write(name, &read(name));
    }
    write("scheme/fast.rs", &read("scheme/fast.rs"));
    // Edit 1.
    assert!(read("scheme/rounds.S").contains("b2s_rounds:"));
    write("scheme/rounds.S", "");

    // Edits 3 and 4.
    let scheme = replace_once(
        &read("scheme.rs"),
        "        (0..=u32::MAX).find_map(|counter| {\n            let hash = prefix",
        "        crate::hooks::counter_range().find_map(|counter| {\n            let hash = prefix",
    );
    let scheme = replace_once(
        &scheme,
        "    fn f(&self, address: &impl Address, value: &Node) -> Node {\n        Array(self.short.hash(&address.compressed().0, &value.0))\n    }",
        "    fn f(&self, address: &impl Address, value: &Node) -> Node {\n        let compressed = address.compressed();\n        let mut node = Array(self.short.hash(&compressed.0, &value.0));\n        crate::hooks::fault_tap(&compressed.0, &mut node.0);\n        node\n    }",
    );
    let scheme = replace_once(
        &scheme,
        "    fn h(&self, address: &impl Address, left: &Node, right: &Node) -> Node {\n        Array(\n            self.short\n                .hash(&address.compressed().0, [left.0, right.0].as_flattened()),\n        )\n    }",
        "    fn h(&self, address: &impl Address, left: &Node, right: &Node) -> Node {\n        let compressed = address.compressed();\n        let mut node = Array(\n            self.short\n                .hash(&compressed.0, [left.0, right.0].as_flattened()),\n        );\n        crate::hooks::fault_tap(&compressed.0, &mut node.0);\n        node\n    }",
    );
    let scheme = replace_once(
        &scheme,
        "        Array(digest[..N].try_into().unwrap())\n    }\n    /// The secret start of chain",
        "        let mut node = Array(digest[..N].try_into().unwrap());\n        crate::hooks::fault_tap(&address.compressed().0, &mut node.0);\n        node\n    }\n    /// The secret start of chain",
    );
    // The bench build signs with other fixture keys, so only the bench's own tests run in it.
    let fixture_tests = "all(test, not(feature = \"bench\"))";
    write(
        "scheme.rs",
        &(scheme + &tests_mod(fixture_tests, "scheme_tests.rs")),
    );
    write(
        "sign.rs",
        &(read("sign.rs") + &tests_mod(fixture_tests, "sign_tests.rs")),
    );
    write(
        "scheme/bench.rs",
        &(read("scheme/bench.rs") + &tests_mod("all(test, feature = \"bench\")", "bench_tests.rs")),
    );

    // Edit 2.
    let mut main = read("main.rs");
    let body = main
        .find("\nmod address;")
        .expect("main.rs declares its modules");
    assert!(main[..body].lines().all(|line| line.starts_with("//!")
        || line.starts_with("#![")
        || line.starts_with("//")
        || line.is_empty()));
    main = main[body..].to_string();
    for module in ["address", "fixture", "scheme", "sign"] {
        main = replace_once(&main, &format!("\nmod {module};"), "");
    }
    main = replace_once(
        &main,
        "#[cfg(target_os = \"nanosplus\")]\n    const GLYPH",
        "#[cfg(all())]\n    const GLYPH",
    );
    main = replace_once(
        &main,
        "#[cfg(target_os = \"flex\")]\n    const GLYPH",
        "#[cfg(any())]\n    const GLYPH",
    );
    let app_rs = format!(
        "#[allow(unused_imports)]\nuse crate::{{address, fixture, scheme, sign}};\n{main}{}",
        tests_mod(fixture_tests, "app_tests.rs")
    );
    write("app.rs", &app_rs);

    write(
        "../firmware.rs",
        &format!(
            "#[path = {:?}]\n#[allow(clippy::all)]\nmod firmware {{\n    pub mod address;\n    pub mod fixture;\n    \
             pub mod scheme;\n    pub mod sign;\n}}\npub use firmware::{{address, fixture, scheme, sign}};\n\n\
             /// `main.rs`: the command handler.\n#[path = {:?}]\n#[allow(clippy::all)]\n\
             #[cfg_attr(feature = \"bench\", allow(dead_code, unreachable_code))]\npub mod app;\npub use app::AppSW;\n",
            out,
            out.join("app.rs"),
        ),
    );
    println!("cargo::rerun-if-changed={}", Path::new("src").display());
}

/// `text` with the one occurrence of `from` replaced by `to`.
fn replace_once(text: &str, from: &str, to: &str) -> String {
    assert_eq!(
        text.matches(from).count(),
        1,
        "the app's source changed: expected one {from:?}"
    );
    text.replacen(from, to, 1)
}
