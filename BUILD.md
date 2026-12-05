# Reproducing the checks

Install elan and Python 3.10 or newer. From a fresh checkout run

```sh
lake exe cache get
python tools/verify.py
```

The manifest pins mathlib to `0df444a360eaa60ab8c11dca51a86af692955474` and Lean to 4.33.1. The verifier checks the dependency revision, compiles the complete source with warnings as errors, checks the axiom report for the final rational statement, and runs three finite computations using the Python standard library. On systems where Python is named `python3`, use that executable.

The numerical checks alone can be run with `python tools/check_theorems_modp.py`, `python tools/check_identity.py`, and `python tools/check_lean_interface.py`. These check the polynomial at every field element for each odd prime through 17, the lifting identities, and finite instances of the Lean hypotheses. The transcript filenames match the corresponding scripts. [Verification outputs](verification/)

For the English manuscript run `pdflatex sun-4-8-i.tex` twice from the `paper` directory. The Chinese manuscript gives the alternate cycle-support proof.
