/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

PalomarChallenge.lean — Formal Palomar target specification for
"Arithmetic Tensor Geometry for Erdős Problem #142" (Campaign 20, Pillars I–V).
-/

import ATGKCycleBehrend
import ATGTwoErrorSliceRank
import ATGAdelicSmith
import ATGFontaineWittPowerful
import ATGAbelianCodeDuality

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarChallenge

/-- Target I: Generalized `k`-cycle Behrend-average extraction for ALL `k = m + 1 ≥ 3`
    extending OpenAI `[AT]` Lemma 4.3 (`k = 3`). -/
def Target_PillarI_KCycle_Behrend_Extraction : Prop :=
  ∀ (m M n : Nat), 2 ≤ m →
    ∀ (B : List Nat), ATGKCycleBehrend.AvgFree m B → 1 ≤ M → (∀ b ∈ B, b < M) →
    m * (M - 1) < n →
    ∀ (coords : Fin (m + 1) → Nat × Nat),
    (∀ j : Fin (m + 1), (coords j).1 < n - m * (M - 1) ∧ (coords j).2 ∈ B) →
    ATGKCycleBehrend.cycleTensor m n
      (fun j => ATGKCycleBehrend.partyEmb m j (coords j).1 (coords j).2) =
      if (∀ j : Fin (m + 1), coords j = coords 0) then 1 else 0

/-- Target II-A: Exact two-error minor divisibility + all-`s` Hadamard/AM-GM rigidity (`[AT]` Thm 2.1). -/
def Target_PillarII_TwoError_Rigidity : Prop :=
  ∀ (s R q b D : Nat), 0 < D →
    ∀ (C A B : Fin s → Fin s → Int) (U : Fin s → Fin R → Int) (V : Fin R → Fin s → Int),
    (∀ i j, A i j = ATGTwoErrorSliceRank.sumFinInt R (fun r => U i r * V r j)) →
    (∀ i j, (D : Int) ^ b * C i j = A i j + (D : Int) ^ (q + b) * B i j) →
    ATGTwoErrorSliceRank.det s C ≠ 0 →
    ∀ (rowSq : Fin s → Nat),
    (ATGTwoErrorSliceRank.det s C).natAbs ^ 2 ≤ ATGTwoErrorSliceRank.prodListNat (List.finRange s) rowSq →
    D ^ (2 * (q + b) * (s - R)) * s ^ s ≤
      D ^ (2 * b * s) * (ATGTwoErrorSliceRank.sumListNat (List.finRange s) rowSq) ^ s

/-- Target II-B: Sharp rank-1 matrix (`b = q(r-1)`) and rank-1 3-tensor (`b = q(d^2-1)`) impostors. -/
def Target_PillarII_Rank1_Impostors : Prop :=
  (∀ (M r : Nat), 2 ≤ M → (hr : 1 ≤ r) →
    let u : Fin r → Nat := fun i => M ^ i.val
    let v : Fin r → Nat := fun j => M ^ (r - 1 - j.val)
    let Z_int : Fin r → Fin r → Nat := fun i j => u i * v j
    (∀ i : Fin r, Z_int i i = M ^ (r - 1)) ∧
    (∀ i j : Fin r, i.val < j.val → M * Z_int i j ≤ M ^ (r - 1)) ∧
    (Z_int ⟨r - 1, by omega⟩ ⟨0, by omega⟩ = M ^ (2 * (r - 1)))) ∧
  (∀ (M d : Nat), 2 ≤ M → 1 ≤ d →
    let u : Fin d → Nat := fun i => M ^ i.val
    let v : Fin d → Nat := fun j => M ^ (d * j.val)
    let w : Fin d → Nat := fun k => M ^ ((d + 1) * (d - 1 - k.val))
    let T_int : Fin d → Fin d → Fin d → Nat := fun i j k => u i * v j * w k
    (∀ i : Fin d, T_int i i i = M ^ (d * d - 1)) ∧
    (∀ i j k : Fin d, (j.val < k.val ∨ (j.val = k.val ∧ i.val < k.val)) →
      M * T_int i j k ≤ M ^ (d * d - 1)))

/-- Target III: Exact cleared-integer adelic Smith-factor comparison (`[SAC]` §1 / Book Thm 13.3)
    + multi-prime CRT strict placewise-choice advantage. -/
def Target_PillarIII_Adelic_Smith_CRT : Prop :=
  (∀ (ps : List Nat) (q lam detAbs frobSq : Nat) (vmax : Nat → Nat) (v : Nat → Fin q → Nat),
    ATGAdelicSmith.PairwiseCoprime ps → 0 < detAbs →
    (∀ p ∈ ps, ∀ j : Fin q, v p j ≤ vmax p) →
    (∀ p ∈ ps, p ^ ATGTwoErrorSliceRank.sumListNat (List.finRange q) (v p) ∣ detAbs) →
    detAbs ^ 2 * q ^ q ≤ frobSq ^ q →
    (ATGTwoErrorSliceRank.prodListNat ps (fun p => q ^ q * p ^ (q * lam * vmax p))) ^ 2 * q ^ (q * lam) ≤
      (ATGTwoErrorSliceRank.prodListNat ps (fun p =>
        (ATGTwoErrorSliceRank.sumListNat (List.finRange q) (fun j => p ^ (lam * (vmax p - v p j)))) ^ q)) ^ 2 *
        frobSq ^ (q * lam)) ∧
  (∀ (q lam : Nat), 1 ≤ lam → ∀ (places : List (Nat × Nat)),
    (∀ pk ∈ places, 2 ≤ pk.1 ∧ pk.2 < q) →
    ∀ j ∈ places, 2 ≤ places.length →
    ATGAdelicSmith.placeNum q j.1 lam * ATGTwoErrorSliceRank.prodListNat places (fun pk => ATGAdelicSmith.placeDen q pk.2 pk.1 lam) <
      ATGAdelicSmith.placeDen q j.2 j.1 lam * ATGTwoErrorSliceRank.prodListNat places (fun pk => ATGAdelicSmith.placeNum q pk.1 lam))

/-- Target IV-A: Fontaine two-layer valuation separation + Witt-carry 3-AP decomposition in `Z/p^2 Z`. -/
def Target_PillarIV_Fontaine_Witt : Prop :=
  (∀ (p : Int), 2 ≤ p → ∀ (u : ATGFontaineWittPowerful.Jet), ¬ (p ∣ u.val) →
    (¬ (p ∣ (ATGFontaineWittPowerful.Jet.mul (ATGFontaineWittPowerful.Jet.pow ⟨p, 1⟩ 1) u).dval)) ∧
    (∀ m : Nat, 2 ≤ m → ¬ (p ∣ (m : Int) * u.val) →
      p ^ (m - 1) ∣ (ATGFontaineWittPowerful.Jet.mul (ATGFontaineWittPowerful.Jet.pow ⟨p, 1⟩ m) u).dval ∧
      ¬ (p ^ m ∣ (ATGFontaineWittPowerful.Jet.mul (ATGFontaineWittPowerful.Jet.pow ⟨p, 1⟩ m) u).dval)) ∧
    (∀ m : Nat, 2 ≤ m → (p ∣ (m : Int)) →
      p ^ m ∣ (ATGFontaineWittPowerful.Jet.mul (ATGFontaineWittPowerful.Jet.pow ⟨p, 1⟩ m) u).dval)) ∧
  (∀ (p x0 x1 y0 y1 z0 z1 : Int), 2 ≤ p →
    (0 ≤ x0 ∧ x0 < p) → (0 ≤ y0 ∧ y0 < p) → (0 ≤ z0 ∧ z0 < p) →
    let x := x0 + p * x1
    let y := y0 + p * y1
    let z := z0 + p * z1
    ((p * p ∣ x + z - 2 * y) ↔
      (p ∣ x0 + z0 - 2 * y0) ∧ (p ∣ x1 + z1 + ATGFontaineWittPowerful.wittCarry p x0 y0 z0 - 2 * y1)) ∧
    ((p ∣ x0 + z0 - 2 * y0) →
      (ATGFontaineWittPowerful.wittCarry p x0 y0 z0 = -1 ∨
       ATGFontaineWittPowerful.wittCarry p x0 y0 z0 = 0 ∨
       ATGFontaineWittPowerful.wittCarry p x0 y0 z0 = 1) ∧
      (ATGFontaineWittPowerful.wittCarry p x0 y0 z0 = 0 ↔ x0 + z0 = 2 * y0)))

/-- Target IV-B: Unconditional powerful 3-AP modular obstructions, certified zero gap for `1 ≤ d ≤ 23`
    up to `n + d ≤ 500`, and minimal witnesses `(1, 25, 49)` and `(8, 36, 64)`. -/
def Target_PillarIV_Powerful_3AP_Census : Prop :=
  (∀ n d : Nat, d < n →
    ATGFontaineWittPowerful.IsPowerful (n - d) →
    ATGFontaineWittPowerful.IsPowerful n →
    ATGFontaineWittPowerful.IsPowerful (n + d) →
    (d % 2 = 1 → 4 ∣ n) ∧
    (d % 4 = 2 → n % 2 = 1) ∧
    (d % 3 ≠ 0 → 9 ∣ (n - d) ∨ 9 ∣ n ∨ 9 ∣ (n + d))) ∧
  (∀ n d : Nat, 1 ≤ d → d ≤ 23 → d < n → n + d ≤ 500 →
    ¬ (ATGFontaineWittPowerful.IsPowerful (n - d) ∧
       ATGFontaineWittPowerful.IsPowerful n ∧
       ATGFontaineWittPowerful.IsPowerful (n + d))) ∧
  ((ATGFontaineWittPowerful.IsPowerful 1 ∧ ATGFontaineWittPowerful.IsPowerful 25 ∧
    ATGFontaineWittPowerful.IsPowerful 49 ∧ 1 + 49 = 2 * 25) ∧
   (ATGFontaineWittPowerful.IsPowerful 8 ∧ ATGFontaineWittPowerful.IsPowerful 36 ∧
    ATGFontaineWittPowerful.IsPowerful 64 ∧ 8 + 64 = 2 * 36))

/-- Target V-A: Novel exact telescopic MDS cut-integrand identity for all `k ≥ 3, 2r ≤ k`
    and the `k = 3` vs `k ≥ 4` `C_{kAP}(m)` phase transition (`2 cos(π/k)` midpoint-polygon law). -/
def Target_PillarV_Telescopic_KAP_Spectral : Prop :=
  (∀ k r : Nat, 2 * r ≤ k → ∀ s : Nat → Int,
    ATGAbelianCodeDuality.sumRangeInt (k - 1) (fun i =>
      (min (i + 1) (min (k - 1 - i) r) : Int) * (s (i + 1) - s i)) =
    ATGAbelianCodeDuality.sumRangeInt r (fun j => s (k - 1 - j) - s j)) ∧
  (∀ s : Nat → Int,
    (ATGAbelianCodeDuality.sumRangeInt 2 (fun i =>
      (min (i + 1) (min (2 - i) 1) : Int) * (s (i + 1) - s i)) = s 2 - s 0) ∧
    (∀ k : Nat, 4 ≤ k →
      ATGAbelianCodeDuality.sumRangeInt (k - 1) (fun i =>
        (min (i + 1) (min (k - 1 - i) 2) : Int) * (s (i + 1) - s i)) =
      (s (k - 1) + s (k - 2)) - (s 0 + s 1)))

/-- Target V-B: Finite-`n` Bose-Einstein vs Fermi-Dirac generating-function duality & dominance. -/
def Target_PillarV_Bose_Fermi_Duality : Prop :=
  (∀ x n : Nat,
    ATGAbelianCodeDuality.sumRangeInt (n + 1)
      (fun k => (ATGAbelianCodeDuality.choose n k : Int) * (x : Int) ^ k) =
    ((1 + x : Int)) ^ n) ∧
  (∀ n m : Nat, 1 ≤ n →
    ATGAbelianCodeDuality.sumRangeInt (m + 1) (fun j =>
      (if j % 2 = 0 then (1 : Int) else -1) *
      (ATGAbelianCodeDuality.choose n j : Int) *
      (ATGAbelianCodeDuality.multisetCoeff n (m - j) : Int)) =
    if m = 0 then 1 else 0) ∧
  (∀ n k : Nat, 1 ≤ n →
    ATGAbelianCodeDuality.choose n k ≤ ATGAbelianCodeDuality.multisetCoeff n k ∧
    (2 ≤ n → 2 ≤ k → ATGAbelianCodeDuality.choose n k < ATGAbelianCodeDuality.multisetCoeff n k))

end PalomarChallenge
