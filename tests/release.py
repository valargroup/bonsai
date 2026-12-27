"""Exercise the packaged crates as a consumer, without uploading to a registry."""

import os
import shutil
import subprocess
import tarfile
import tempfile
import tomllib
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CORE = "zpq-blake2-core"
STANDARD = "zpq-blake2-160"
LITE = "zpq-blake2-144"


def cargo(directory, *args):
    subprocess.run(["cargo", *args], cwd=directory, check=True)


def next_compatible(version):
    base, _, pre = version.partition("-")
    if pre:
        label, number = pre.rsplit(".", 1)
        return f"{base}-{label}.{int(number) + 1}"
    line, patch = base.rsplit(".", 1)
    return f"{line}.{int(patch) + 1}"


def bump_core(manifest):
    text = manifest.read_text()
    version = tomllib.loads(text)["package"]["version"]
    newer = next_compatible(version)
    manifest.write_text(text.replace(f'version = "{version}"', f'version = "{newer}"', 1))
    if tomllib.loads(manifest.read_text())["package"]["version"] != newer:
        raise ValueError(f"Could not update the core version in {manifest}")
    return newer


class ReleaseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temporary = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temporary.cleanup)
        cls.root = Path(temporary.name)
        cargo(ROOT, "package", "--workspace", "--locked", "--allow-dirty", "--no-verify",
              "--offline", "--target-dir", str(cls.root))
        cls.crates = {}
        for archive in (cls.root / "package").glob("*.crate"):
            with tarfile.open(archive) as package:
                package.extractall(cls.root, filter="data")
            path = cls.root / archive.stem
            name = tomllib.loads((path / "Cargo.toml").read_text())["package"]["name"]
            cls.crates[name] = path

    def test_core_vectors_outside_the_repository(self):
        # Keep the original test name so removing or disabling the test cannot pass silently.
        test = "tests::vectors_on_disk_are_the_reference_signer_output"
        result = subprocess.run(
            ["cargo", "test", "--locked", "--offline", "--release", "--lib",
             "--features", "standard,sign", "--", "--exact", test],
            cwd=self.crates[CORE], env={k: v for k, v in os.environ.items() if k != "ZPQ_BLESS"},
            stdout=subprocess.PIPE, text=True,
        )
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn(f"test {test} ... ok", result.stdout)

    def test_workspace_accepts_a_compatible_core_update(self):
        # Cargo resolves every member even when packaging only one profile.
        workspace = self.root / "workspace"
        workspace.mkdir()
        for directory in ("crates", "tests", "examples"):
            shutil.copytree(ROOT / directory, workspace / directory)
        shutil.copy(ROOT / "Cargo.toml", workspace)
        bump_core(workspace / "crates/core/Cargo.toml")
        cargo(workspace, "tree", "--offline", "--depth", "1")

    def test_either_profile_can_upgrade_core_first(self):
        for upgraded, unchanged in [(LITE, STANDARD), (STANDARD, LITE)]:
            with self.subTest(upgraded=upgraded):
                app = self.root / upgraded
                (app / "src").mkdir(parents=True)
                (app / "src/lib.rs").write_text("")
                # Model a compatible release without changing either real package.
                shutil.copytree(self.crates[CORE], app / "core", ignore=shutil.ignore_patterns("target"))
                newer = bump_core(app / "core/Cargo.toml")
                shutil.copytree(self.crates[upgraded], app / "upgraded")
                public = app / "upgraded/Cargo.toml"
                dep = tomllib.loads(public.read_text())["dependencies"][CORE]
                requirement = f'version = "{dep["version"]}"'
                prefix, section = public.read_text().split(f"[dependencies.{CORE}]")
                updated = section.replace(requirement, f'version = "{newer}"', 1)
                public.write_text(f"{prefix}[dependencies.{CORE}]{updated}")
                deps = tomllib.loads(public.read_text())["dependencies"]
                self.assertEqual(deps[CORE]["version"], newer)
                (app / "Cargo.toml").write_text(f'''[package]
name = "consumer"
version = "0.0.0"
edition = "2021"
[dependencies]
{upgraded} = {{ path = "upgraded" }}
{unchanged} = {{ path = "../{self.crates[unchanged].name}" }}
[patch.crates-io]
{CORE} = {{ path = "core" }}
''')
                cargo(app, "check", "--offline")
                packages = tomllib.loads((app / "Cargo.lock").read_text())["package"]
                self.assertEqual([p["version"] for p in packages if p["name"] == CORE], [newer])


if __name__ == "__main__":
    unittest.main()
