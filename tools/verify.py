"""Check the pinned dependency, the conditional Lean theorem and the finite computations."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
REVISION = "0df444a360eaa60ab8c11dca51a86af692955474"


def run(*args):
    return subprocess.run(args, cwd=ROOT, check=True, capture_output=True, encoding="utf-8")


def main():
    mathlib = ROOT / ".lake" / "packages" / "mathlib"
    revision = run("git", "-C", str(mathlib), "rev-parse", "HEAD").stdout.strip()
    if revision != REVISION:
        raise SystemExit(f"Unexpected mathlib revision {revision}")
    kernel = run("lake", "env", "lean", "-DwarningAsError=true", "Sun48.lean")
    print(kernel.stdout, end="")
    expected = "'Sun48.sun_conj_4_8_i_rat' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if expected not in kernel.stdout.splitlines():
        raise SystemExit("The expected rational-theorem axiom report is missing.")
    for name in ("check_identity", "check_theorems_modp", "check_lean_interface"):
        subprocess.run([sys.executable, "-X", "utf8", str(ROOT / "tools" / (name + ".py"))],
                       cwd=ROOT, check=True)
    print("Lean and all three exact-arithmetic checks passed.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as failure:
        sys.stderr.write((failure.stdout or "") + (failure.stderr or ""))
        raise SystemExit(failure.returncode)
