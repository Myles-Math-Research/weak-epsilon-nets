"""Compile the sources in an empty directory, test the statement interfaces and replay."""
from pathlib import Path
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = ("Questions Rank Tangent Generic Fibres Transfer Charts Support Counting "
           "Main Clipping Applications Budgets Weighted Charge Lines Improved Rounding "
           "Loss Finish Interval Realize Audit").split()
PIN = "9f37cc761325f2521e375a9d4aff26e28033a0588798679b84f6d4510478602e"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def run(args, cwd, env, fail=False):
    print("+", *args, flush=True)
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8")
    print(p.stdout, end="", flush=True)
    if fail:
        if p.returncode != 1 or p.stdout.count("error:") != 1 or "type mismatch" not in p.stdout.lower():
            raise SystemExit("Expected one type mismatch.")
    elif p.returncode:
        raise SystemExit(p.returncode)
    return p.stdout


def negative(folder, env, cmd, spec):
    for name, old, new in [("Six", "c*r^2", "c*r"), ("Projection", "S.card ≤ d", "S.card ≤ d+1")]:
        body = spec.split("def " + name + " : Prop :=", 1)[1].split("\n\n", 1)[0].split("\nend", 1)[0]
        if body.count(old) != 1:
            raise SystemExit("Cannot generate the weaker statement.")
        bad = ("import Questions\nnamespace Nets\n" +
               "def Weaker : Prop :=" + body.replace(old, new) + "\n" +
               f"example (h : Weaker) : {name} := h\nend Nets\n")
        (folder / "Negative.lean").write_text(bad, encoding="utf-8")
        s = run(cmd + ["Negative.lean"], folder, env, fail=True)
        if name not in s or "Weaker" not in s:
            raise SystemExit("Unexpected negative control.")
        print("Correctly rejected weakened", name, flush=True)
    (folder / "Negative.lean").unlink()


def check_axioms(report):
    expected = re.findall(r"^#print axioms (\S+)", (HERE / "Audit.lean").read_text(encoding="utf-8"), re.M)
    results = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", report)
    if len(expected) != 55 or sorted(x for x, _ in results) != sorted(expected):
        raise SystemExit("Incomplete axiom report.")
    for name, values in results:
        if set(map(str.strip, values.split(","))) - STANDARD:
            raise SystemExit("Unexpected dependency of " + name)
    print("Axiom reports accepted for", len(results), "declarations.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="Replay the import closure from scratch")
    args = parser.parse_args()
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    paths = [str(Path(x).resolve()) for x in env.get("LEAN_PATH", "").split(os.pathsep) if x]
    lean = shutil.which("lean")
    checker = shutil.which("leanchecker")
    if not lean or not checker or not paths:
        raise SystemExit("Run with Lean 4.33.1, leanchecker and an initialized mathlib LEAN_PATH.")
    if "version 4.33.1," not in run([lean, "--version"], Path.cwd(), env):
        raise SystemExit("Use Lean 4.33.1.")
    if set(HERE.glob("*.lean")) != {HERE / (x + ".lean") for x in MODULES}:
        raise SystemExit("Unexpected Lean source list.")
    spec = (HERE / "Questions.lean").read_text(encoding="utf-8")
    if hashlib.sha256(spec.encode()).hexdigest() != PIN:
        raise SystemExit("Specification digest differs.")
    print("Specification", PIN, flush=True)
    with tempfile.TemporaryDirectory(prefix="weak-net-") as td:
        folder = Path(td).resolve()
        env["LEAN_PATH"] = os.pathsep.join([str(folder)] + paths)
        cmd = [lean, "-j1", "-DautoImplicit=false"]
        for mod in MODULES:
            src = mod + ".lean"
            body = (HERE / src).read_text(encoding="utf-8")
            if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|run_tac|run_elab)\b", body):
                raise SystemExit("Unexpected declaration or tactic in " + src)
            (folder / src).write_text(body, encoding="utf-8")
            report = run(cmd + ["-o", mod + ".olean", src], folder, env)
            if mod == "Audit":
                check_axioms(report)
        negative(folder, env, cmd, spec)
        replay = ["--fresh", "Audit"] if args.fresh else MODULES
        run([checker, "-v"] + replay, folder, env)
    print("PASS. Temporary build removed.")


if __name__ == "__main__":
    main()
