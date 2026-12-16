/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

ATGAdelicSmith.lean — Pillar III of "Arithmetic Tensor Geometry for Erdős Problem #142":
1. Exact Cleared-Integer Smith-Factor Adelic Comparison (OpenAI [SAC] §1 / Book Thm 13.3):
   Combines All-`q` Integer AM-GM, Finite-Place Product Formula (pairwise coprime prime
   powers dividing `|det M| = ∏ d_j`), and Hadamard-AM-GM Frobenius bound into the exact
   cleared-integer adelic inequality across ANY finite set of distinct primes `P`.
2. Strict Monotonicity of the Local `p`-adic Rank-Drop Gap `g_p(T_m) = 1 - log_2(1 + p^{-m*lam})`
   in cleared exact integers for every prime `p ≥ 2`, `lam ≥ 1`, and `m1 < m2`.
3. Exact Multi-Prime CRT Placewise-Choice Advantage on Composite Progression-Free Moduli
   `M = ∏ p_i` (strictly dominating every single-place evaluation for `r ≥ 2` primes, plus
   certified concrete comparisons at Erdős #142 CRT moduli `M = 15 = 3*5` and `M = 105 = 3*5*7`).

Zero-Mathlib, zero-sorry, zero-admit, zero-native_decide, strictly standard Lean 4.35.0 axioms.
-/

import ATGTwoErrorSliceRank

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ATGAdelicSmith

open ATGTwoErrorSliceRank (sumListNat prodListNat int_am_gm_all_s)

/-! ## Section 1. Finite-Place Product Formula & Single-Place Smith AM-GM Bound -/

/-- Pairwise coprimality of a list of natural numbers. -/
def PairwiseCoprime : List Nat → Prop
  | [] => True
  | a :: as => (∀ b ∈ as, Nat.Coprime a b) ∧ PairwiseCoprime as

theorem coprime_pow_left {a b k : Nat} (h : Nat.Coprime a b) : Nat.Coprime (a ^ k) b := by
  induction k with
  | zero => exact Nat.coprime_one_left b
  | succ m ih =>
    rw [Nat.pow_succ]
    exact Nat.Coprime.mul_left ih h

theorem coprime_pow_right {a b k : Nat} (h : Nat.Coprime a b) : Nat.Coprime a (b ^ k) :=
  (coprime_pow_left h.symm).symm

theorem coprime_prodList_right {a : Nat} {L : List Nat} {f : Nat → Nat}
    (h : ∀ x ∈ L, Nat.Coprime a (f x)) : Nat.Coprime a (prodListNat L f) := by
  induction L with
  | nil => exact Nat.coprime_one_right a
  | cons x xs ih =>
    simp only [prodListNat]
    exact Nat.Coprime.mul_right (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

/-- **Finite-Place Product Divisibility:** If `ps` are pairwise coprime and `p ^ e(p) ∣ N` for
    every `p ∈ ps`, then `∏_{p ∈ ps} p ^ e(p) ∣ N` (and if `N > 0`, `∏ p ^ e(p) ≤ N`). -/
theorem prod_coprime_pows_dvd (ps : List Nat) (e : Nat → Nat) (N : Nat)
    (hCop : PairwiseCoprime ps) (hdvd : ∀ p ∈ ps, p ^ e p ∣ N) :
    prodListNat ps (fun p => p ^ e p) ∣ N := by
  induction ps with
  | nil => exact Nat.one_dvd N
  | cons p qs ih =>
    simp only [PairwiseCoprime] at hCop
    simp only [prodListNat]
    have hp : p ^ e p ∣ N := hdvd p (List.Mem.head _)
    have hqs : prodListNat qs (fun q => q ^ e q) ∣ N :=
      ih hCop.2 (fun q hq => hdvd q (List.Mem.tail _ hq))
    have hcp : Nat.Coprime (p ^ e p) (prodListNat qs (fun q => q ^ e q)) :=
      coprime_prodList_right (fun q hq => coprime_pow_right (coprime_pow_left (hCop.1 q hq)))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcp hp hqs

/-- Single-prime cleared-denominator Smith-factor AM-GM bound:
    Let `v : Fin q → Nat` be the `p`-adic valuations of Smith factors `d_1, ..., d_q`, bounded by `vmax`.
    With cleared `p`-adic weights `w_j = p^(lam * (vmax - v_j))` (`w_j / p^(lam*vmax) = |d_j|_p^lam`):
      `q^q * p^(q * lam * vmax) ≤ p^(lam * ∑ v_j) * (∑ w_j)^q`. -/
theorem single_place_smith_amgm (p q lam vmax : Nat) (v : Fin q → Nat)
    (hv : ∀ j : Fin q, v j ≤ vmax) :
    q ^ q * p ^ (q * lam * vmax) ≤
      p ^ (lam * sumListNat (List.finRange q) v) *
      (sumListNat (List.finRange q) (fun j => p ^ (lam * (vmax - v j)))) ^ q := by
  let w : Fin q → Nat := fun j => p ^ (lam * (vmax - v j))
  have hamgm := int_am_gm_all_s ((List.finRange q).map w)
  have hlen : ((List.finRange q).map w).length = q := by simp
  have hsum : sumListNat ((List.finRange q).map w) id = sumListNat (List.finRange q) w := by
    have haux : ∀ (L : List (Fin q)), sumListNat (L.map w) id = sumListNat L w := by
      intro L; induction L with | nil => rfl | cons _ _ ih => simp [sumListNat, ih]
    exact haux (List.finRange q)
  have hprod : prodListNat ((List.finRange q).map w) id = prodListNat (List.finRange q) w := by
    have haux : ∀ (L : List (Fin q)), prodListNat (L.map w) id = prodListNat L w := by
      intro L; induction L with | nil => rfl | cons _ _ ih => simp [prodListNat, ih]
    exact haux (List.finRange q)
  rw [hlen, hsum, hprod] at hamgm
  -- Compute exact product `p^(lam * ∑ v_j) * ∏ p^(lam * (vmax - v_j)) = p^(q * lam * vmax)`!
  have hprod_pow : ∀ (L : List (Fin q)),
      p ^ (lam * sumListNat L v) * prodListNat L w = p ^ (L.length * lam * vmax) := by
    intro L
    induction L with
    | nil => simp [sumListNat, prodListNat]
    | cons j js ih =>
      simp only [sumListNat, prodListNat, List.length_cons]
      have hj : v j ≤ vmax := hv j
      have hmul : p ^ (lam * (v j + sumListNat js v)) * (p ^ (lam * (vmax - v j)) * prodListNat js w) =
          (p ^ (lam * v j) * p ^ (lam * (vmax - v j))) * (p ^ (lam * sumListNat js v) * prodListNat js w) := by
        rw [Nat.mul_add, Nat.pow_add]; grind
      rw [hmul, ih, ← Nat.pow_add, ← Nat.pow_add]
      congr 1
      have h1 : lam * v j + lam * (vmax - v j) = lam * vmax := by
        rw [← Nat.mul_add, show v j + (vmax - v j) = vmax by omega]
      rw [h1]
      grind
  have hpeq := hprod_pow (List.finRange q)
  rw [List.length_finRange] at hpeq
  calc q ^ q * p ^ (q * lam * vmax)
      = q ^ q * (p ^ (lam * sumListNat (List.finRange q) v) * prodListNat (List.finRange q) w) := by rw [hpeq]
    _ = p ^ (lam * sumListNat (List.finRange q) v) * (q ^ q * prodListNat (List.finRange q) w) := by grind
    _ ≤ p ^ (lam * sumListNat (List.finRange q) v) * (sumListNat (List.finRange q) w) ^ q :=
        Nat.mul_le_mul_left _ hamgm

/-- Product of `a p ≤ b p` over a list `ps`. -/
theorem prodListNat_le {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) : prodListNat L f ≤ prodListNat L g := by
  induction L with
  | nil => exact Nat.le_refl 1
  | cons x xs ih =>
    simp only [prodListNat]
    exact Nat.mul_le_mul (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem prodListNat_mul {α : Type} (L : List α) (f g : α → Nat) :
    prodListNat L (fun x => f x * g x) = prodListNat L f * prodListNat L g := by
  induction L with
  | nil => simp [prodListNat]
  | cons _ _ ih => simp only [prodListNat, ih]; grind

theorem prodListNat_pow {α : Type} (L : List α) (f : α → Nat) (k : Nat) :
    prodListNat L (fun x => (f x) ^ k) = (prodListNat L f) ^ k := by
  induction L with
  | nil => simp [prodListNat]
  | cons _ _ ih => simp only [prodListNat, ih, Nat.mul_pow]

/-- **HEADLINE THEOREM III.1 (EXACT SMITH-FACTOR ADELIC COMPARISON — OPENAI `[SAC]` §1 / BOOK THM 13.3):**
    For ANY finite set of pairwise coprime primes `ps`, ANY dimension `q`, ANY exponent `lam ≥ 1`,
    ANY nonzero determinant `detAbs > 0` with `p ^ (∑_j v_p(j)) ∣ detAbs` for all `p ∈ ps`
    and Hadamard-AM-GM bound `detAbs^2 * q^q ≤ frobSq^q`:
      `(∏_{p ∈ ps} q^q * p^(q * lam * vmax p))^2 * q^(q * lam) ≤`
      `(∏_{p ∈ ps} (∑_j p^(lam * (vmax p - v p j)))^q)^2 * frobSq^(q * lam)`!
    Equivalently: `∏_{p ∈ ps} (q / ∑_j |d_j|_p^lam)^(1/lam) ≤ ||M||_F / sqrt(q)`. -/
theorem adelic_smith_comparison_cleared (ps : List Nat) (q lam detAbs frobSq : Nat)
    (vmax : Nat → Nat) (v : Nat → Fin q → Nat)
    (hCop : PairwiseCoprime ps)
    (hDetPos : 0 < detAbs)
    (hv : ∀ p ∈ ps, ∀ j : Fin q, v p j ≤ vmax p)
    (hdvd : ∀ p ∈ ps, p ^ sumListNat (List.finRange q) (v p) ∣ detAbs)
    (hHadAMGM : detAbs ^ 2 * q ^ q ≤ frobSq ^ q) :
    (prodListNat ps (fun p => q ^ q * p ^ (q * lam * vmax p))) ^ 2 * q ^ (q * lam) ≤
      (prodListNat ps (fun p => (sumListNat (List.finRange q) (fun j => p ^ (lam * (vmax p - v p j)))) ^ q)) ^ 2 *
        frobSq ^ (q * lam) := by
  -- Step 1: Multiply the single-place AM-GM bounds across all `p ∈ ps`!
  have hprod_le :
      prodListNat ps (fun p => q ^ q * p ^ (q * lam * vmax p)) ≤
      prodListNat ps (fun p => p ^ (lam * sumListNat (List.finRange q) (v p))) *
      prodListNat ps (fun p => (sumListNat (List.finRange q) (fun j => p ^ (lam * (vmax p - v p j)))) ^ q) := by
    rw [← prodListNat_mul]
    exact prodListNat_le ps _ _ (fun p hp => single_place_smith_amgm p q lam (vmax p) (v p) (hv p hp))
  -- Step 2: By the finite-place product formula, `∏ p^(∑ v_p) ∣ detAbs`, hence `≤ detAbs`!
  have hpf_dvd : prodListNat ps (fun p => p ^ sumListNat (List.finRange q) (v p)) ∣ detAbs :=
    prod_coprime_pows_dvd ps (fun p => sumListNat (List.finRange q) (v p)) detAbs hCop hdvd
  have hpf_le : prodListNat ps (fun p => p ^ sumListNat (List.finRange q) (v p)) ≤ detAbs :=
    Nat.le_of_dvd hDetPos hpf_dvd
  have hpf_lam : prodListNat ps (fun p => p ^ (lam * sumListNat (List.finRange q) (v p))) ≤ detAbs ^ lam := by
    have heq : prodListNat ps (fun p => p ^ (lam * sumListNat (List.finRange q) (v p))) =
        (prodListNat ps (fun p => p ^ sumListNat (List.finRange q) (v p))) ^ lam := by
      rw [← prodListNat_pow]
      have hcongr : ∀ (L : List Nat),
          prodListNat L (fun p => p ^ (lam * sumListNat (List.finRange q) (v p))) =
          prodListNat L (fun p => (p ^ sumListNat (List.finRange q) (v p)) ^ lam) := by
        intro L; induction L with
        | nil => rfl
        | cons a as ih => simp only [prodListNat, ih, ← Nat.pow_mul, Nat.mul_comm]
      exact hcongr ps
    rw [heq]
    exact Nat.pow_le_pow_left hpf_le lam
  -- Step 3: Square and combine with `(detAbs^2 * q^q)^lam ≤ (frobSq^q)^lam`!
  let Lhs := prodListNat ps (fun p => q ^ q * p ^ (q * lam * vmax p))
  let Sprod := prodListNat ps (fun p => (sumListNat (List.finRange q) (fun j => p ^ (lam * (vmax p - v p j)))) ^ q)
  have h1 : Lhs ≤ detAbs ^ lam * Sprod :=
    Nat.le_trans hprod_le (Nat.mul_le_mul_right Sprod hpf_lam)
  have h2 : Lhs ^ 2 ≤ detAbs ^ (2 * lam) * Sprod ^ 2 := by
    have hsq := Nat.pow_le_pow_left h1 2
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm lam 2] at hsq
    exact hsq
  have hhad_lam : detAbs ^ (2 * lam) * q ^ (q * lam) ≤ frobSq ^ (q * lam) := by
    have hl := Nat.pow_le_pow_left hHadAMGM lam
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hl
    exact hl
  calc Lhs ^ 2 * q ^ (q * lam)
      ≤ (detAbs ^ (2 * lam) * Sprod ^ 2) * q ^ (q * lam) := Nat.mul_le_mul_right _ h2
    _ = Sprod ^ 2 * (detAbs ^ (2 * lam) * q ^ (q * lam)) := by grind
    _ ≤ Sprod ^ 2 * frobSq ^ (q * lam) := Nat.mul_le_mul_left _ hhad_lam

/-! ## Section 2. Strict Monotonicity of the Local `p`-adic Rank-Drop Gap -/

/-- **HEADLINE THEOREM III.2 (Strict Monotonicity of Local `p`-adic Rank-Drop Factor `2 / (1 + p^{-m*lam})`):**
    For a `2×2` Smith matrix `T_m = diag(1, p^m)` (mod-`p^m` rank drop `2 → 1`), its cleared local
    Smith ratio is `(2 * p^(m*lam)) / (p^(m*lam) + 1)`. For EVERY `p ≥ 2`, `lam ≥ 1`, and `m1 < m2`:
      `1 < 2*p^(m1*lam)/(p^(m1*lam)+1) < 2*p^(m2*lam)/(p^(m2*lam)+1) < 2` (for `m1 ≥ 1`),
    proving the `p`-adic rank-drop gap `g_p(T_m) = 1 - log_2(1 + p^{-m*lam})` is strictly increasing in `m`! -/
theorem padic_rank_drop_gap_strict_mono (p lam m1 m2 : Nat) (hp : 2 ≤ p) (hlam : 1 ≤ lam)
    (hm : m1 < m2) :
    -- Cross-multiplied strict inequality: `2*p^(m1*lam)/(p^(m1*lam)+1) < 2*p^(m2*lam)/(p^(m2*lam)+1)`
    (2 * p ^ (m1 * lam)) * (p ^ (m2 * lam) + 1) < (2 * p ^ (m2 * lam)) * (p ^ (m1 * lam) + 1) ∧
    -- Strictly below `2`
    2 * p ^ (m2 * lam) < 2 * (p ^ (m2 * lam) + 1) ∧
    -- Strictly above `1` whenever `1 ≤ m1`
    (1 ≤ m1 → p ^ (m1 * lam) + 1 < 2 * p ^ (m1 * lam)) := by
  have hp1 : 1 < p := by omega
  have hexp : m1 * lam < m2 * lam := Nat.mul_lt_mul_of_pos_right hm (by omega)
  have hpow : p ^ (m1 * lam) < p ^ (m2 * lam) := Nat.pow_lt_pow_right hp1 hexp
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (2 * p ^ (m1 * lam)) * (p ^ (m2 * lam) + 1) =
        2 * (p ^ (m1 * lam) * p ^ (m2 * lam)) + 2 * p ^ (m1 * lam) := by grind
    have h2 : (2 * p ^ (m2 * lam)) * (p ^ (m1 * lam) + 1) =
        2 * (p ^ (m1 * lam) * p ^ (m2 * lam)) + 2 * p ^ (m2 * lam) := by grind
    rw [h1, h2]; omega
  · omega
  · intro hm1
    have hpos : 1 ≤ m1 * lam := Nat.mul_pos (by omega) (by omega)
    have hlt : 1 < p ^ (m1 * lam) := by
      calc 1 = p ^ 0 := rfl
        _ < p ^ (m1 * lam) := Nat.pow_lt_pow_right hp1 hpos
    omega

/-! ## Section 3. Multi-Prime CRT Placewise-Choice Advantage on Progression-Free Moduli -/

/-- Exact cleared numerator and denominator of the single-prime rank-drop factor
    `q / (k + (q - k) * p^{-lam}) = (q * p^lam) / (k * p^lam + (q - k))`. -/
def placeNum (q p lam : Nat) : Nat := q * p ^ lam
def placeDen (q k p lam : Nat) : Nat := k * p ^ lam + (q - k)

/-- Every nontrivial mod-`p` rank drop (`k < q`, `p ≥ 2`, `lam ≥ 1`) gives a strictly-greater-than-1 factor! -/
theorem place_factor_gt_one (q k p lam : Nat) (hk : k < q) (hp : 2 ≤ p) (hlam : 1 ≤ lam) :
    placeDen q k p lam < placeNum q p lam := by
  unfold placeDen placeNum
  have hpl : 1 < p ^ lam := by
    calc 1 = p ^ 0 := rfl
      _ < p ^ lam := Nat.pow_lt_pow_right (by omega) (by omega)
  have hqk : 1 ≤ q - k := by omega
  have hsplit : q * p ^ lam = k * p ^ lam + (q - k) * p ^ lam := by
    rw [← Nat.add_mul, show k + (q - k) = q by omega]
  rw [hsplit]
  have hgt : q - k < (q - k) * p ^ lam := by
    calc q - k = (q - k) * 1 := (Nat.mul_one _).symm
      _ < (q - k) * p ^ lam := Nat.mul_lt_mul_of_pos_left hpl hqk
  omega

/-- **HEADLINE THEOREM III.3 (Exact Multi-Prime CRT Placewise-Choice Advantage):**
    For ANY composite modulus with `r ≥ 2` distinct prime factors having nontrivial mod-`p_i`
    rank drops (`k_i < q`), the multi-place adelic product STRICTLY EXCEEDS EVERY single-place
    evaluation `(placeNum q p_j lam) / (placeDen q k_j p_j lam)`! -/
theorem crt_multi_place_strict_advantage (q lam : Nat) (hlam : 1 ≤ lam)
    (places : List (Nat × Nat)) -- list of `(p_i, k_i)` pairs
    (hValid : ∀ pk ∈ places, 2 ≤ pk.1 ∧ pk.2 < q)
    (j : Nat × Nat) (hj : j ∈ places) (hLen : 2 ≤ places.length) :
    placeNum q j.1 lam * prodListNat places (fun pk => placeDen q pk.2 pk.1 lam) <
      placeDen q j.2 j.1 lam * prodListNat places (fun pk => placeNum q pk.1 lam) := by
  -- Extract `j` from `places` to split `places` into `j` and a non-empty remainder `rest`!
  have hsplit : ∀ (L : List (Nat × Nat)), j ∈ L → 2 ≤ L.length →
      (∀ pk ∈ L, 2 ≤ pk.1 ∧ pk.2 < q) →
      placeNum q j.1 lam * prodListNat L (fun pk => placeDen q pk.2 pk.1 lam) <
        placeDen q j.2 j.1 lam * prodListNat L (fun pk => placeNum q pk.1 lam) := by
    intro L hjL hL2 hVL
    -- Prove strict inequality for `rest`: `prodDen rest < prodNum rest` whenever `rest` is non-empty!
    have hrest_lt : ∀ (R : List (Nat × Nat)), 1 ≤ R.length → (∀ pk ∈ R, 2 ≤ pk.1 ∧ pk.2 < q) →
        prodListNat R (fun pk => placeDen q pk.2 pk.1 lam) <
          prodListNat R (fun pk => placeNum q pk.1 lam) := by
      intro R hR1 hVR
      induction R with
      | nil => simp at hR1
      | cons x xs ihx =>
        have hx := hVR x (List.Mem.head _)
        have hfx := place_factor_gt_one q x.2 x.1 lam hx.2 hx.1 hlam
        have hdx_pos : 0 < placeDen q x.2 x.1 lam := by
          unfold placeDen; have h1 := hx.2; omega
        simp only [prodListNat]
        cases xs with
        | nil => simp [prodListNat]; exact hfx
        | cons y ys =>
          have hys := ihx (by simp) (fun pk hpk => hVR pk (List.Mem.tail _ hpk))
          have hny_pos : 0 < prodListNat (y :: ys) (fun pk => placeNum q pk.1 lam) := by
            have hy := hVR y (List.Mem.tail _ (List.Mem.head _))
            have hfy := place_factor_gt_one q y.2 y.1 lam hy.2 hy.1 hlam
            have : 0 < prodListNat (y :: ys) (fun pk => placeDen q pk.2 pk.1 lam) ∨
                   0 < prodListNat (y :: ys) (fun pk => placeNum q pk.1 lam) := Or.inr (by omega)
            omega
          calc placeDen q x.2 x.1 lam * prodListNat (y :: ys) (fun pk => placeDen q pk.2 pk.1 lam)
              < placeDen q x.2 x.1 lam * prodListNat (y :: ys) (fun pk => placeNum q pk.1 lam) :=
                Nat.mul_lt_mul_of_pos_left hys hdx_pos
            _ < placeNum q x.1 lam * prodListNat (y :: ys) (fun pk => placeNum q pk.1 lam) :=
                Nat.mul_lt_mul_of_pos_right hfx hny_pos
    -- Split `L` at the first occurrence of `j`: `L = pre ++ j :: post` with `pre.length + post.length ≥ 1`
    have hdecomp : ∃ pre post : List (Nat × Nat), L = pre ++ j :: post := List.append_of_mem hjL
    rcases hdecomp with ⟨pre, post, rfl⟩
    have hpp : ∀ (A B : List (Nat × Nat)) (f : Nat × Nat → Nat),
        prodListNat (A ++ B) f = prodListNat A f * prodListNat B f := by
      intro A B f; induction A with | nil => simp [prodListNat] | cons _ _ ih => simp [prodListNat, ih, Nat.mul_assoc]
    have hrest_nonempty : 1 ≤ (pre ++ post).length := by
      simp only [List.length_append, List.length_cons] at hL2 ⊢; omega
    have hVrest : ∀ pk ∈ pre ++ post, 2 ≤ pk.1 ∧ pk.2 < q := fun pk hpk => by
      apply hVL pk
      rcases List.mem_append.mp hpk with h1 | h2
      · exact List.mem_append.mpr (Or.inl h1)
      · exact List.mem_append.mpr (Or.inr (List.Mem.tail _ h2))
    have hlt := hrest_lt (pre ++ post) hrest_nonempty hVrest
    rw [hpp pre post, hpp pre post] at hlt
    rw [hpp pre (j :: post), hpp pre (j :: post)]
    simp only [prodListNat]
    have hjV := hVL j (List.mem_append.mpr (Or.inr (List.Mem.head _)))
    have hNj_pos : 0 < placeNum q j.1 lam := by
      unfold placeNum; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hDj_pos : 0 < placeDen q j.2 j.1 lam := by
      unfold placeDen; omega
    have hND_pos : 0 < placeNum q j.1 lam * placeDen q j.2 j.1 lam := Nat.mul_pos hNj_pos hDj_pos
    have hmul := Nat.mul_lt_mul_of_pos_left hlt hND_pos
    calc placeNum q j.1 lam * (prodListNat pre (fun pk => placeDen q pk.2 pk.1 lam) *
            (placeDen q j.2 j.1 lam * prodListNat post (fun pk => placeDen q pk.2 pk.1 lam)))
        = (placeNum q j.1 lam * placeDen q j.2 j.1 lam) *
            (prodListNat pre (fun pk => placeDen q pk.2 pk.1 lam) *
             prodListNat post (fun pk => placeDen q pk.2 pk.1 lam)) := by grind
      _ < (placeNum q j.1 lam * placeDen q j.2 j.1 lam) *
            (prodListNat pre (fun pk => placeNum q pk.1 lam) *
             prodListNat post (fun pk => placeNum q pk.1 lam)) := hmul
      _ = placeDen q j.2 j.1 lam * (prodListNat pre (fun pk => placeNum q pk.1 lam) *
            (placeNum q j.1 lam * prodListNat post (fun pk => placeNum q pk.1 lam))) := by grind
  exact hsplit places hj hLen hValid

/-- Concrete Erdős #142 CRT Cap-Set Moduli Certificate (`M = 15 = 3*5` and `M = 105 = 3*5*7` at `q = 3, k = 2, lam = 1`):
    Multi-place factor `(9/7) * (15/11) = 135/77 > 1.753` strictly beats `9/7 = 1.285`, `15/11 = 1.363`,
    and `M = 105` achieves `(9/7)*(15/11)*(21/15) = 2835/1155 = 27/11 > 2.454`! -/
theorem erdos142_crt_15_105_placewise_cert :
    placeNum 3 3 1 * placeNum 3 5 1 * placeDen 3 2 5 1 >
      placeDen 3 2 3 1 * placeDen 3 2 5 1 * placeNum 3 5 1 ∧
    placeNum 3 3 1 * placeNum 3 5 1 * placeNum 3 7 1 * 11 >
      placeDen 3 2 3 1 * placeDen 3 2 5 1 * placeDen 3 2 7 1 * 26 := by
  decide

end ATGAdelicSmith
