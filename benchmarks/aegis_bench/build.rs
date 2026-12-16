fn main() {
    let v = std::process::Command::new(
        std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into()),
    )
    .arg("--version")
    .output()
    .ok()
    .and_then(|o| String::from_utf8(o.stdout).ok())
    .map(|s| s.trim().to_string())
    .unwrap_or_else(|| "rustc ?".into());
    println!("cargo:rustc-env=RUSTC_VERSION={v}");
    let arch = std::env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_else(|_| "?".into());
    println!("cargo:rustc-env=TARGET_ARCH={arch}");
    println!("cargo:rerun-if-changed=build.rs");
}
