/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

AdversarialTests.lean — Negative controls and boundary sharpness theorems proving that
key hypotheses across all 5 Pillars of Campaign 20 are genuinely load-bearing and
cannot be silently dropped or weakened.
-/

import ATGKCycleBehrend
import ATGTwoErrorSliceRank
import ATGAdelicSmith
import ATGFontaineWittPowerful
import ATGAbelianCodeDuality

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AdversarialTests

/-- Adversarial Control 1 (Pillar I): `[0, 1, 2]` is NOT `2`-average-free (`0 + 2 = 2 * 1`),
    confirming the `AvgFree` hypothesis is non-vacuous and rules out nontrivial 3-APs. -/
theorem adv1_ap3_fails_avgfree : ¬ ATGKCycleBehrend.AvgFree 2 [0, 1, 2] := by
  intro h
  have hall := h [0, 2] (by decide)
    (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> simp)
    1 (by simp) (by decide)
  have h01 : (0 : Nat) = 1 := hall 0 (by simp)
  omega

/-- Adversarial Control 2 (Pillar II): `[1, 2, 3]` fails `IsAP3Free` and has an off-diagonal
    `1` entry in `ap3Tensor` (`ap3Tensor 1 2 3 = 1`), showing diagonal-tensor equivalence is sharp. -/
theorem adv2_ap3_breaks_diag_tensor :
    ¬ ATGTwoErrorSliceRank.IsAP3Free [1, 2, 3] ∧
    ATGTwoErrorSliceRank.ap3Tensor 1 2 3 = 1 := by
  refine ⟨?_, by decide⟩
  intro h
  have := h 1 (by simp) 2 (by simp) 3 (by simp) (by decide)
  omega

/-- Adversarial Control 3 (Pillar II): At `M = 2, r = 4`, the sharp rank-1 matrix impostor
    has lower-left entry `2^(2*(4-1)) = 64 > 8 = 2^(4-1)`, showing the lower-triangular entry
    bound `b = q(r-1)` is genuinely forced (cannot be shrunk to `O(1)`). -/
theorem adv3_impostor_offdiag_blowup :
    (2 : Nat) ^ (2 * (4 - 1)) = 64 ∧ (2 : Nat) ^ (4 - 1) = 8 ∧ 8 < 64 ∧
    ((2 : Nat) ^ (4 - 1) * (2 : Nat) ^ (4 - 1 - 0) = (2 : Nat) ^ (2 * (4 - 1))) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact (ATGTwoErrorSliceRank.rank1_matrix_impostor_sharp 2 4 (by decide) (by decide)).2.2

/-- Adversarial Control 4 (Pillar III): If there is NO mod-`p` rank drop (`k = q`), the single-place
    adelic factor collapses to `1` (`placeDen q q p lam = placeNum q p lam`), proving `k < q` is
    necessary for strict multi-place advantage! -/
theorem adv4_no_rank_drop_kills_place_factor (q p lam : Nat) :
    ATGAdelicSmith.placeDen q q p lam = ATGAdelicSmith.placeNum q p lam := by
  unfold ATGAdelicSmith.placeDen ATGAdelicSmith.placeNum
  omega

/-- Adversarial Control 5 (Pillar IV): Order-1 simple zero (`p = 5, m = 1, u = 1`) does NOT get
    annihilated mod `5` in the Fontaine derivative (`(5 + xi)^1` has `dval = 1`), whereas
    Order-2 powerful zero (`m = 2`) has `5 ∣ dval` (`dval = 10`)! -/
theorem adv5_fontaine_order1_vs_order2_sharp :
    ¬ ((5 : Int) ∣ (ATGFontaineWittPowerful.Jet.pow ⟨5, 1⟩ 1).dval) ∧
    ((5 : Int) ∣ (ATGFontaineWittPowerful.Jet.pow ⟨5, 1⟩ 2).dval) := by
  decide

/-- Adversarial Control 6 (Pillar IV): `12 = 2^2 * 3` is NOT powerful (prime `3` divides `12`
    but `9 ∤ 12`), confirming `IsPowerful` cleanly rejects non-powerful multiples of squares. -/
theorem adv6_twelve_not_powerful : ¬ ATGFontaineWittPowerful.IsPowerful 12 := by
  intro h
  have h9 := h.2 3 ATGFontaineWittPowerful.isPrime_3 (by decide)
  rcases h9 with ⟨k, hk⟩
  omega

/-- Adversarial Control 7 (Pillar V): Dropping coprimality `gcd(s, m) = 1` BREAKS two-coordinate
    uniqueness of `C_{kAP}(m)`! For `m = 4, k = 3`, `(x1, d1) = (0, 0)` and `(x2, d2) = (0, 2)`
    agree at BOTH coordinates `i = 0` and `j = 2` (`0 = 0`, `0 + 2*2 ≡ 0 mod 4`), yet `d1 ≠ d2`! -/
theorem adv7_noncoprime_kap_breaks_uniqueness :
    ATGAbelianCodeDuality.kapCodeword 4 3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ =
      ATGAbelianCodeDuality.kapCodeword 4 3 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ ∧
    ATGAbelianCodeDuality.kapCodeword 4 3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ =
      ATGAbelianCodeDuality.kapCodeword 4 3 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩ ∧
    (⟨0, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by
  decide

/-- Adversarial Control 8 (Pillar V): For `k = 1` or `n = 1`, Bose and Fermi coincide
    (`choose n 1 = multisetCoeff n 1`), proving the `2 ≤ n` and `2 ≤ k` hypotheses for strict
    dominance in `bose_dominates_fermi_all` are SHARP! -/
theorem adv8_bose_fermi_equality_boundary (n : Nat) (hn : 1 ≤ n) :
    ATGAbelianCodeDuality.choose n 1 = ATGAbelianCodeDuality.multisetCoeff n 1 ∧
    ATGAbelianCodeDuality.choose 1 n = (if n = 1 then 1 else 0) ∧
    ATGAbelianCodeDuality.multisetCoeff 1 n = 1 := by
  cases n with
  | zero => omega
  | succ n' =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [ATGAbelianCodeDuality.multisetCoeff]
    · cases n' with
      | zero => decide
      | succ m => rfl
    · simp only [ATGAbelianCodeDuality.multisetCoeff]
      simpa using ATGAbelianCodeDuality.choose_self (n' + 1)

end AdversarialTests
