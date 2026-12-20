# Replication Guide

## Prerequisites
- Python 3.9+ (stdlib only for verifiers; `numpy` + `matplotlib` only if regenerating figures)
- Lean `4.35.0` via `elan` (`lean/lean-toolchain` pins `leanprover/lean4:v4.35.0`)
- Optional: Tectonic (to recompile `paper/main.tex`)

## Step-by-Step Verification

1. **Run both independent zero-float Python verifiers (+ 8 + 8 adversarial controls):**
   ```bash
   python3 verify.py --controls
   python3 verify_independent.py --controls
   ```
2. **Build the zero-Mathlib Lean 4.35.0 suite and run strict axiom audit:**
   ```bash
   cd lean
   lake build
   lake env lean -DwarningAsError=true VerifyAxioms.lean
   ```
3. **Run the 6-kernel audit:**
   ```bash
   python3 lean/run_multi_kernel_audit.py
   ```
4. **Verify frozen checksums:**
   ```bash
   sha256sum -c CHECKSUMS.sha256
   ```

## Check the released study and the current verification files

The research release is [v1.0.1](https://github.com/0thernes/erdos-142-arithmetic-tensor-geometry/releases/tag/v1.0.1) at [`0ca93203d6c9`](https://github.com/0thernes/erdos-142-arithmetic-tensor-geometry/tree/0ca93203d6c91f8384ebb943539c5ff48e5ca103).
The checks below were added after that tag. Run them at the repository revision under review, in a clean LF checkout with Python 3.12 and the Lean version selected by `lean/lean-toolchain`. The Lake package uses its own internal version. Record the Git revision with any replay.

```sh
git rev-parse HEAD
work=$(mktemp -d)
git ls-files -z > "$work/paths"
python3 -B scripts/check_evidence.py --tracked "$work/paths"
(
  cd lean &&
  lake build &&
  lake env lean -DwarningAsError=true VerifyAxioms.lean > "$work/axioms"
) &&
python3 -B scripts/check_evidence.py --tracked "$work/paths" --axioms "$work/axioms"
```

The first check compares the file list with Git and verifies SHA-256 digests of the checkout, excluding the checksum list itself. In a source archive, omit `--tracked` to verify only the listed files. The second check also requires all 54 distinct named Lean reports, in source order. It permits only `propext`, `Classical.choice` and `Quot.sound` and compares each dependency list to the saved output. Changes in dependencies require review, including changes that remove an axiom. A dependency report alone cannot establish that a formal statement captures its intended mathematical claim.
