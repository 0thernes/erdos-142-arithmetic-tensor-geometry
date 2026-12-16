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
