"""Rebuild and replay the proofs and optionally run the executable regressions."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def build_order():
    """Check the regression executable and the proof suite, dependencies first."""
    seen = set()
    order = []

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        src = (ROOT / (name + ".lean")).read_text(encoding="utf-8")
        for dep in re.findall(r"^import (\w+)\s*$", src, re.MULTILINE):
            visit(dep)
        order.append(name)

    visit("Regression")
    visit("RAMRegression")
    visit("Audit")  # The final module prints the proof dependency reports.
    missing = {p.stem for p in ROOT.glob("*.lean")} - seen
    if missing:
        raise RuntimeError("Unverified Lean modules: " + ", ".join(sorted(missing)))
    return order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--independent", action="store_true",
                        help="also check the exported proof closure with Nanoda")
    parser.add_argument("--stress", action="store_true",
                        help="also run exhaustive tests, two partial jumps and machine regressions")
    args = parser.parse_args()
    modules = build_order()
    src = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (\S+)", src, re.MULTILINE)
    if not names or len(names) != len(set(names)):
        raise RuntimeError("Expected distinct proof entry points")
    with tempfile.TemporaryDirectory(prefix="leftmost-") as tmp:
        out = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)

        # elan may expose lean without exposing leanexport or nanoda_bin.
        # Prefer binaries from the same toolchain that compiles the modules.
        prefix = subprocess.check_output(
            ["lean", "--print-prefix"], cwd=ROOT, env=env, encoding="utf-8"
        ).strip()

        def tool(name):
            exe = Path(prefix) / "bin" / (name + (".exe" if os.name == "nt" else ""))
            return str(exe) if exe.is_file() else name

        def run(name, *args):
            print("+", name, *args, flush=True)
            result = subprocess.run(
                [tool(name), *args], cwd=ROOT, env=env, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, encoding="utf-8", errors="replace",
            )
            if result.stdout:
                print(result.stdout, end="", flush=True)
            result.check_returncode()
            return result.stdout

        run("lean", "--version")
        for mod in modules:
            report = run("lean", "-DwarningAsError=true", "-o",
                         str(out / (mod + ".olean")), mod + ".lean")
        for name in names:
            lines = [ln for ln in report.splitlines() if ln.startswith("'" + name + "' ")]
            if len(lines) != 1:
                raise RuntimeError("Missing or duplicate axiom report for " + name)
            if lines[0].endswith("does not depend on any axioms"):
                continue
            deps = re.search(r"depends on axioms: \[(.+)\]$", lines[0])
            if not deps or not set(deps[1].split(", ")) <= ALLOWED:
                raise RuntimeError("Unexpected dependencies for " + name)
        # Replay each file separately to bound memory on smaller machines.
        for mod in modules:
            run("leanchecker", "-v", mod)
        if args.independent:
            export = out / "proofs.ndjson"
            with export.open("wb") as f:
                subprocess.run([tool("leanexport"), "Audit", "--", *names],
                               cwd=ROOT, env=env, stdout=f, check=True)
            run("leanchecker", "--from-export", str(export))
            config = out / "nanoda.json"
            config.write_text(json.dumps({
                "export_file_path": str(export), "num_threads": 3,
                "permitted_axioms": sorted(ALLOWED), "unpermitted_axiom_hard_error": True,
                "nat_extension": True, "string_extension": True,
                "pp_to_stdout": True, "pp_declars": [], "print_success_message": True,
            }), encoding="utf-8")
            run("nanoda_bin", str(config))
        if args.stress:
            run("lean", "-DwarningAsError=true", "--run", "Regression.lean")
            run("lean", "-DwarningAsError=true", "--run", "RAMRegression.lean")
        print(f"OK: {len(modules)} modules and {len(names)} proof entry points.")


if __name__ == "__main__":
    main()
