# Claims Ledger

All formal claims below are machine-checked from scratch in zero-Mathlib Lean 4.35.0 (`lean/ATG*.lean` and `lean/PalomarSolution.lean`) and audited across 6 independent checkers (`lean/MULTI_KERNEL_AUDIT.json`).

| Claim ID | Pillar | Headline Lean Theorem | Verification Status |
|---|---|---|---|
| **C1** | Pillar I | `ATGKCycleBehrend.k_cycle_behrend_tensor_extraction` | **Kernel-verified (6 checkers)** |
| **C2** | Pillar II | `ATGTwoErrorSliceRank.two_error_hadamard_amgm_rigidity` | **Kernel-verified (6 checkers)** |
| **C3** | Pillar II | `ATGTwoErrorSliceRank.rank1_matrix_impostor_sharp` & `rank1_tensor3_impostor_sharp` | **Kernel-verified (6 checkers)** |
| **C4** | Pillar III | `ATGAdelicSmith.adelic_smith_comparison_cleared` & `crt_multi_place_strict_advantage` | **Kernel-verified (6 checkers)** |
| **C5** | Pillar IV | `ATGFontaineWittPowerful.fontaine_two_layer_separation` & `witt_carry_3ap_decomposition` | **Kernel-verified (6 checkers)** |
| **C6** | Pillar IV | `ATGFontaineWittPowerful.powerful_3ap_modular_obstructions`, `powerful_3ap_none_d1_23_le_500`, `minimal_powerful_3ap_witnesses` | **Kernel-verified (6 checkers)** |
| **C7** | Pillar V | `ATGAbelianCodeDuality.telescopic_mds_cut_integrand` & `kap_cut_integrand_k3_vs_k_ge_4` | **Kernel-verified (6 checkers)** |
| **C8** | Pillar V | `ATGAbelianCodeDuality.fermi_dirac_exterior_genfun`, `bose_einstein_symm_reciprocal`, `bose_dominates_fermi_all` | **Kernel-verified (6 checkers)** |

**Explicitly NOT claimed:**
- Resolution of Erdős Problem #142 ($r_k(N)$ asymptotics) or Beal's conjecture.
- Formal verification of external unrefereed December 2026 preprints (`[AT]`, `[SAC]`, `[Beal]`); none are imported as axioms.
- External journal peer review.
