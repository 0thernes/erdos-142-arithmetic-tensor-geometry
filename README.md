# Arithmetic Tensor Geometry for Erdős Problem #142

**[Research release v1.0.1](https://github.com/0thernes/erdos-142-arithmetic-tensor-geometry/releases/tag/v1.0.1)** · [Reproduce the checks](REPLICATION.md) · [Dependencies of 54 named declarations](lean/ExpectedAxioms.txt)

The [eight comparison targets](lean/PalomarChallenge.lean) and their [proofs](lean/PalomarSolution.lean) are separate from the finite Python tests. The dependency comparison covers the declarations requested by [VerifyAxioms.lean](lean/VerifyAxioms.lean). The historical multi-kernel receipt records its own run.

**Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Contact:** `0_0@0thernes.art` · **GitHub:** [0thernes](https://github.com/0thernes)  
**License:** Apache-2.0 (`Copyright 2026 Alexander Stephen Donahue`) · **Toolchain:** Lean `4.35.0` (zero Mathlib)

> **Honest Status Notice:** Erdős Problem #142 (asymptotics of $r_k(N)$) remains **OPEN** worldwide. Inspired by December 2026 arithmetic tensor geometry (ATG), superadditive adelic comparison (SAC), and Fontaine two-layer jet frameworks, this repository records Lean 4.35.0 proofs of the named finite and algebraic statements in the five pillars below. Those proofs use no Mathlib. They do not give an asymptotic formula for $r_k(N)$, and they do not import the cited December 2026 preprints as axioms. This preprint has not undergone external journal peer review.

---

## Five Machine-Checked Pillars (8 Palomar Targets, 54 Audited Theorems)

1. **Pillar I (`ATGKCycleBehrend.lean`) — All-$k$ Cycle Behrend Extraction ($k \ge 3$):**  
   Euclidean sphere $m$-average-freeness, carry-free base-$(m B_0)$ encoding, all-$k$ ($k = m+1 \ge 3$) cycle-to-diagonal tensor extraction extending `[AT]` Lemma 4.3 beyond triangles ($k = 3$), exact spectral $k$-cycle TSP inequality, and Campaign-18 Behrend constant bridge.
2. **Pillar II (`ATGTwoErrorSliceRank.lean`) — Two-Error Slice-Rank Rigidity & Sharp Impostors:**  
   3-AP-free $\iff$ diagonal incidence tensor, constructive Laplace `det` + multilinearity + alternating/rank-drop vanishing, exact two-error minor divisibility (`[AT]` Thm 2.1), all-$s$ integer Bernoulli & AM–GM + Hadamard rigidity, two-wire orientation packing, and sharp rank-1 matrix ($b = q(r-1)$) & rank-1 3-tensor ($b = q(d^2-1)$) impostors.
3. **Pillar III (`ATGAdelicSmith.lean`) — Adelic Smith Comparison & Multi-Prime CRT Dominance:**  
   Exact cleared-integer adelic Smith-factor comparison (`[SAC]` §1), strict monotonicity of the local $p$-adic rank-drop gap, and strict multi-prime CRT placewise-choice advantage over every single prime place (illustrated explicitly at $M = 15 \mapsto 135/77$, $M = 105 \mapsto 27/11$, $M = 1155 \mapsto 81/23$).
4. **Pillar IV (`ATGFontaineWittPowerful.lean`) — Fontaine Two-Layer Jets, Witt Carries, & Powerful 3-APs:**  
   Discrete Fontaine jet ring $\mathcal{J}_p = \mathbb{Z}[\xi]/(\xi^2)$, Order-1 vs. Order-2 (tame & wild) valuation separation, exact Witt-carry 3-AP stratification in $\mathbb{Z}/p^2\mathbb{Z}$, unconditional mod-4 and mod-9 modular obstructions for powerful 3-APs, certified **zero powerful 3-APs for $1 \le d \le 23$** ($n + d \le 500$ in Lean 4; extended to $10^6$ in exact Python), and minimal witnesses `(1, 25, 49)` ($d = 24$) and `(8, 36, 64)` ($d = 28$).
5. **Pillar V (`ATGAbelianCodeDuality.lean`) — Abelian-Code Cut-Rank Duality, Regular $k$-Gon Law, & Bose–Fermi:**  
   Lean checks the abelian-code cut-rank identity (`[AT]` Eq. (A.7)), the exact cut-rank trichotomy of $C_{k\mathrm{AP}}(m)$, the telescopic MDS cut-integrand identity for all $k \ge 3$ and $2r \le k$, and finite-$n$ Bose–Einstein vs. Fermi–Dirac generating duality & strict dominance (`[AT]` Appendix B). The regular $k$-gon spectral law $H(T_{C_{k\mathrm{AP}}(m)}; P_k) = 2\cos(\pi/k)\Delta(P_k)\log_2 m$ is a stated specialization in the file header. Lean does not formalize that real-valued law: no declaration uses a real type, `log`, or `cos`.

## Independent Verification Summary

| Verification Layer | Engine / Script | Verdict |
|---|---|---|
| 1. Primary kernel + strict axioms | `lake build` & `lean -DwarningAsError=true VerifyAxioms.lean` | **PASS** (0 warnings, `[propext, Classical.choice, Quot.sound]`) |
| 2. Fresh re-checker | `leanchecker --fresh PalomarSolution` | **PASS** (41.78s) |
| 3. Paranoid checker | `leanchecker-paranoid --fresh PalomarSolution` | **PASS** (46.00s) |
| 4. Independent export checker | `con-leche` (25.29 MB `leanexport`) | **PASS** (1.05s) |
| 5. Independent export checker | `con-ron` (25.29 MB `leanexport`) | **PASS** (0.65s) |
| 6. Independent Rust kernel | `nanoda_bin` (strict allowlist) | **PASS** (2.78s, 4,601 decls, 0 errors) |
| 7. Live tamper test | Injected `sorry` under `-DwarningAsError=true` | **PASS** (rejected, exit code 1) |
| 8. Dual zero-float Python verifiers | `verify.py --controls` & `verify_independent.py --controls` | **PASS** (0 floats, 8 + 8 controls) |

*Note: Upstream `lean4lean` binary is transparently logged as skipped because it does not yet parse Lean 4.35 module headers.*

## Quick Replication

```bash
python3 verify.py --controls
python3 verify_independent.py --controls
cd lean && lake build && lake env lean -DwarningAsError=true VerifyAxioms.lean
```

See [REPLICATION.md](REPLICATION.md), [CLAIMS.md](CLAIMS.md), [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md), and [LIMITATIONS.md](LIMITATIONS.md).
