/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

NonVacuity.lean — Concrete non-vacuity witnesses for all 5 Pillars of
"Arithmetic Tensor Geometry for Erdős Problem #142" (Campaign 20), ensuring
every theorem hypothesis is satisfiable by explicit nontrivial mathematical objects.
-/

import ATGKCycleBehrend
import ATGTwoErrorSliceRank
import ATGAdelicSmith
import ATGFontaineWittPowerful
import ATGAbelianCodeDuality

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NonVacuity

/-- Pillar I witness: `m = 3` (`4`-cycle), `B = [0, 1]` (`3`-average-free subset of `[0, 2)`),
    `M = 2`, `n = 10 > 3 * 1`: diagonal vs off-diagonal extraction fires cleanly. -/
theorem witness_pillar1_k4_cycle :
    ATGKCycleBehrend.AvgFree 3 [0, 1] ∧
    ATGKCycleBehrend.cycleTensor 3 10
      (fun j => ATGKCycleBehrend.partyEmb 3 j 1 0) = 1 ∧
    ATGKCycleBehrend.cycleTensor 3 10
      (fun j => ATGKCycleBehrend.partyEmb 3 j (if j.val = 0 then 1 else 2) 0) = 0 := by
  refine ⟨?_, by decide, by decide⟩
  intro xs hlen hxs y hy havg
  -- Sum of 3 elements from `{0, 1}` equals `3 * y` implies all equal `y`!
  intro u hu
  have hcases : ∀ w ∈ xs, w = 0 ∨ w = 1 := fun w hw => by
    have hm := hxs w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hm
  have hy01 : y = 0 ∨ y = 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    exact hy
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [ATGKCycleBehrend.sumListNat] at havg
  have ha := hcases a (by simp)
  have hb := hcases b (by simp)
  have hc := hcases c (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hy01 with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> simp_all

/-- Pillar II witness: explicit 3-AP-free set `[0, 1, 3, 4]` & rank-1 impostor at `M = 5, r = 3, d = 2`. -/
theorem witness_pillar2_impostor_and_ap3 :
    ATGTwoErrorSliceRank.IsAP3Free [0, 1, 3, 4] ∧
    ((5 : Nat) ^ (3 - 1) * 5 ^ (3 - 1 - 0) = 5 ^ (2 * (3 - 1))) ∧
    ((5 : Nat) ^ 0 * 5 ^ (2 * 0) * 5 ^ ((2 + 1) * (2 - 1 - 0)) = 5 ^ (2 * 2 - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy z hz hap
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl | rfl <;> omega
  · exact (ATGTwoErrorSliceRank.rank1_matrix_impostor_sharp 5 3 (by decide) (by decide)).2.2
  · exact (ATGTwoErrorSliceRank.rank1_tensor3_impostor_sharp 5 2 (by decide) (by decide)).1 ⟨0, by decide⟩

/-- Pillar III witness: multi-prime CRT advantage on `M = 15 = 3 * 5` and `M = 105 = 3 * 5 * 7`
    with explicit instantiation of `crt_multi_place_strict_advantage`. -/
theorem witness_pillar3_crt_15_105 :
    ATGAdelicSmith.placeNum 3 5 1 * ATGTwoErrorSliceRank.prodListNat [(3, 2), (5, 2)] (fun pk => ATGAdelicSmith.placeDen 3 pk.2 pk.1 1) <
      ATGAdelicSmith.placeDen 3 2 5 1 * ATGTwoErrorSliceRank.prodListNat [(3, 2), (5, 2)] (fun pk => ATGAdelicSmith.placeNum 3 pk.1 1) ∧
    ATGAdelicSmith.placeNum 3 7 1 * ATGTwoErrorSliceRank.prodListNat [(3, 2), (5, 2), (7, 2)] (fun pk => ATGAdelicSmith.placeDen 3 pk.2 pk.1 1) <
      ATGAdelicSmith.placeDen 3 2 7 1 * ATGTwoErrorSliceRank.prodListNat [(3, 2), (5, 2), (7, 2)] (fun pk => ATGAdelicSmith.placeNum 3 pk.1 1) := by
  refine ⟨?_, ?_⟩
  · exact ATGAdelicSmith.crt_multi_place_strict_advantage 3 1 (by decide) [(3, 2), (5, 2)]
      (by intro pk hpk; simp at hpk; rcases hpk with rfl | rfl <;> decide)
      (5, 2) (by simp) (by decide)
  · exact ATGAdelicSmith.crt_multi_place_strict_advantage 3 1 (by decide) [(3, 2), (5, 2), (7, 2)]
      (by intro pk hpk; simp at hpk; rcases hpk with rfl | rfl | rfl <;> decide)
      (7, 2) (by simp) (by decide)

/-- Pillar IV witness: minimal powerful 3-APs `(1, 25, 49)` (`d = 24`) and `(8, 36, 64)` (`d = 28`)
    plus nontrivial Witt carry `wittCarry 5 4 1 3 = 1` in `Z / 25 Z`. -/
theorem witness_pillar4_powerful_and_witt :
    ATGFontaineWittPowerful.IsPowerful 1 ∧
    ATGFontaineWittPowerful.IsPowerful 25 ∧
    ATGFontaineWittPowerful.IsPowerful 49 ∧
    ATGFontaineWittPowerful.IsPowerful 8 ∧
    ATGFontaineWittPowerful.IsPowerful 36 ∧
    ATGFontaineWittPowerful.IsPowerful 64 ∧
    ATGFontaineWittPowerful.wittCarry 5 4 1 3 = 1 := by
  have hm := ATGFontaineWittPowerful.minimal_powerful_3ap_witnesses
  exact ⟨hm.1.1, hm.1.2.1, hm.1.2.2.1, hm.2.1.1, hm.2.1.2.1, hm.2.1.2.2.1, by decide⟩

/-- Pillar V witness: concrete telescopic cut-integrand for `k = 5, r = 2` (`C_{5AP}(m)`),
    `k = 6, r = 2` (`C_{6AP}(m)`), and Bose vs Fermi at `(n, k) = (4, 3)` (`4 < 20`). -/
theorem witness_pillar5_kap_and_bose_fermi :
    ATGAbelianCodeDuality.mdsCutRankExp 5 2 2 = 2 ∧
    ATGAbelianCodeDuality.mdsCutRankExp 6 2 3 = 2 ∧
    ATGAbelianCodeDuality.choose 4 3 = 4 ∧
    ATGAbelianCodeDuality.multisetCoeff 4 3 = 20 ∧
    ATGAbelianCodeDuality.choose 4 3 < ATGAbelianCodeDuality.multisetCoeff 4 3 := by
  decide

end NonVacuity
