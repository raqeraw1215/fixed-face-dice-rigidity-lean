"""Build the default Lean target, check pins, and audit all public theorems.

Use --fresh to require an empty project build directory. The dependencies in
.lake/packages can be populated from the Mathlib cache in either mode.
This script only reads project files and writes ordinary build outputs.
Redirect its stdout to keep a transcript.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOW = {"propext", "Classical.choice", "Quot.sound"}


def run(*args, cwd=ROOT):
    proc = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8")
    if proc.returncode:
        print(proc.stdout)
        raise SystemExit(f"{args[0]} failed with status {proc.returncode}")
    return proc.stdout.strip()


def require(test, msg):
    if not test:
        raise SystemExit(msg)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="require no prior project oleans")
    args = parser.parse_args()
    sys.stdout.reconfigure(encoding="utf-8")
    print(run("lean", "--version"))
    print(run("lake", "--version"))
    prior = list((ROOT / ".lake/build").rglob("*.olean"))
    print("Project oleans present before build:", len(prior))
    require(not (args.fresh and prior), "Start from a new checkout for --fresh.")
    lean = [ROOT / "Dice.lean", *sorted((ROOT / "Dice").glob("*.lean")), ROOT / "Audit.lean"]
    inputs = lean + [ROOT / f for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")]
    print("\nSHA-256 of Lean inputs with LF line endings")
    public = set()
    for path in inputs:
        name = path.relative_to(ROOT).as_posix()
        source = path.read_text(encoding="utf-8")
        print(sha256(source.encode()).hexdigest(), name)
        if path in lean:
            banned = r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|sorryAx|trustCompiler)\b"
            require(not re.search(banned, source), f"Review forbidden token in {name}")
            public.update("Dice."+s for s in re.findall(
                r"^(?:theorem |noncomputable def )([\w.]+)", source, re.M))
    print("\n$ lake build", flush=True)
    build = run("lake", "build")
    print(build)
    require("warning:" not in build and "error:" not in build, "Inspect build diagnostics")
    for path in lean[:-1]:
        obj = ROOT / ".lake/build/lib/lean" / path.relative_to(ROOT).with_suffix(".olean")
        require(obj.exists(), f"Missing module {obj.name}")

    print("\nDependency revisions")
    for dep in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]:
        d = ROOT / ".lake/packages" / dep["name"]
        head = run("git", "rev-parse", "HEAD", cwd=d)
        require(head == dep["rev"], f"Wrong revision for {d.name}")
        require(not run("git", "status", "--porcelain", "-uno", cwd=d), f"Tracked changes in {d.name}")
        print(d.name, head)
    print("\n$ lake env lean Audit.lean", flush=True)
    audit = run("lake", "env", "lean", "Audit.lean")
    print(audit)
    seen = set()
    axioms = set()
    for line in audit.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", line)
        require(match, f"Unexpected audit output: {line}")
        seen.add(match[1])
        if match[2]:
            axioms.update(x.strip() for x in match[2].split(","))
    require(public == seen, f"Audit mismatch: {sorted(public ^ seen)}")
    require(axioms <= ALLOW, f"Unexpected axioms: {sorted(axioms - ALLOW)}")
    print(f"\nPASS. {len(seen)} public declarations checked. Axioms:", ", ".join(sorted(axioms)))


if __name__ == "__main__":
    main()
