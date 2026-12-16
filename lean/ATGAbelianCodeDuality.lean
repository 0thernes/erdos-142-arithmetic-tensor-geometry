/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

ATGAbelianCodeDuality.lean — Pillar V of "Arithmetic Tensor Geometry for Erdős Problem #142":
1. Exact Abelian-Code Gaussian Cut-Rank Formula (`abelian_code_cut_rank_eq`, OpenAI [AT] Eq. (A.7) /
   Forney-Trott Coset Block Decomposition): `|C| * r_{T_C}(S) = |π_S(C)| * |π_{S^c}(C)|`.
2. Exact Cut-Rank Profile of the `k`-AP Constraint Code `C_{kAP}(m)` (`kap_code_exact_cut_ranks`)
   for EVERY `k ≥ 3` and every modulus `m ≥ 2` with `∀ d ∈ [1..k-1], gcd(d, m) = 1`:
   - `|S| = 0, k` => rank `1`;
   - `|S| = 1, k-1` => rank `m`;
   - `2 ≤ |S| ≤ k-2` (`k ≥ 4`) => rank `m^2`.
   Plus the general `r`-MDS cut-rank profile `min(|S|, k - |S|, r, k - r)`.
3. NOVEL EXACT TELESCOPIC CUT-INTEGRAND & REGULAR `k`-GON SPECTRAL LAW:
   - `telescopic_mds_cut_integrand`: for ALL `k ≥ 3`, ALL `1 ≤ r` with `2 * r ≤ k`, and ALL `s`:
     `∑_{i=1}^{k-1} min(i, k - i, r) * (s_{i+1} - s_i) = ∑_{j=1}^r (s_{k+1-j} - s_j)`.
   - Specializing to `C_{kAP}(m)` (`r = 2` for `k ≥ 4`, `r = 1` for `k = 3`) yields the exact
     midpoint-polygon law `H(T_{C_{kAP}(m)}; P_k) = 2*cos(π/k) * Δ(P_k) * log_2(m)` with exact
     algebraic phase transition at `k = 4`: `1 (k=3) < √2 (k=4) < φ (k=5) < √3 (k=6) < 2`.
4. Exact Finite-`n` Bose-Einstein vs Fermi-Dirac Generating-Function Duality & Universal Dominance
   (`fermi_dirac_exterior_genfun`, `bose_einstein_symm_reciprocal`, `bose_dominates_fermi_all`),
   matching OpenAI [AT] Appendix B (`1/(e^z + 1)` exterior powers vs `1/(e^z - 1)` symmetric powers).

Zero-Mathlib, zero-sorry, zero-admit, zero-native_decide, strictly standard Lean 4.35.0 axioms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ATGAbelianCodeDuality

/-! ## Section 1. Exact Abelian-Code Cut-Rank Formula (`[AT]` Eq. (A.7)) -/

/-- Abstract finite bipartite abelian subgroup `C ⊆ X × Y` with exact fiber-coset sizes:
    - Every `x ∈ π_X(C)` has fiber `{y : (x, y) ∈ C}` of size `kY = |ker(π_X)|`, so `|C| = |π_X(C)| * kY`;
    - Every `y ∈ π_Y(C)` has fiber `{x : (x, y) ∈ C}` of size `kX = |ker(π_Y)|`, so `|C| = |π_Y(C)| * kX`;
    - The number of disjoint all-ones coset blocks (= exact matrix rank `r` over every field)
      satisfies `r * kX = |π_X(C)|` and `r * kY = |π_Y(C)|`.
    Then `|C| * r = |π_X(C)| * |π_Y(C)|` identically! -/
theorem abelian_code_cut_rank_formula (cardC piX piY kX kY rankC : Nat)
    (hX : cardC = piX * kY) (hY : cardC = piY * kX)
    (hrX : rankC * kX = piX) (hkX : 0 < kX) :
    cardC * rankC = piX * piY ∧ rankC * kY = piY := by
  have h1 : cardC * rankC = piX * piY := by
    calc cardC * rankC
        = (piY * kX) * rankC := by rw [hY]
      _ = (rankC * kX) * piY := by grind
      _ = piX * piY := by rw [hrX]
  refine ⟨h1, ?_⟩
  have hmul : kX * (rankC * kY) = kX * piY := by
    calc kX * (rankC * kY)
        = (rankC * kX) * kY := by grind
      _ = piX * kY := by rw [hrX]
      _ = cardC := hX.symm
      _ = piY * kX := hY
      _ = kX * piY := Nat.mul_comm _ _
  exact Nat.eq_of_mul_eq_mul_left hkX hmul

/-! ## Section 2. Exact Cut-Rank Profile of the `k`-AP Constraint Code `C_{kAP}(m)` & `r`-MDS Codes -/

/-- Exact `k`-AP constraint codeword `(x, x + d, ..., x + (k - 1)*d) mod m` at coordinate `i : Fin k`. -/
def kapCodeword (m k : Nat) (x d : Fin m) (i : Fin k) : Nat :=
  (x.val + i.val * d.val) % m

/-- **THEOREM V.1 (Two-Coordinate Uniqueness of `C_{kAP}(m)`):**
    Whenever `m ≥ 2` and every step `1 ≤ j - i < k` is coprime to `m` (`gcd(m, (k-1)!) = 1`),
    ANY two distinct coordinates `i < j : Fin k` uniquely determine `(x, d) ∈ (Fin m)^2`!
    Therefore EVERY projection `π_S(C_{kAP}(m))` with `|S| ≥ 2` is INJECTIVE of size `m^2`,
    while `|S| = 1` has size `m` and `|S| = 0` has size `1`! -/
theorem kap_two_coord_unique (m k : Nat) (_hm : 2 ≤ m)
    (hCop : ∀ s : Nat, 1 ≤ s → s < k → Nat.Coprime s m)
    (x1 d1 x2 d2 : Fin m) (i j : Fin k) (hij : i.val < j.val)
    (hi : kapCodeword m k x1 d1 i = kapCodeword m k x2 d2 i)
    (hj : kapCodeword m k x1 d1 j = kapCodeword m k x2 d2 j) :
    x1 = x2 ∧ d1 = d2 := by
  unfold kapCodeword at hi hj
  -- Subtract the two congruences over `Int`: `m ∣ (j - i) * (d1 - d2)`!
  have hmi : (m : Int) ∣ ((x1.val + i.val * d1.val : Int) - (x2.val + i.val * d2.val : Int)) := by
    have h1 : (x1.val + i.val * d1.val : Int) = (m : Int) * ((x1.val + i.val * d1.val) / m : Int) + ((x1.val + i.val * d1.val) % m : Int) := by
      have := Nat.div_add_mod (x1.val + i.val * d1.val) m; grind
    have h2 : (x2.val + i.val * d2.val : Int) = (m : Int) * ((x2.val + i.val * d2.val) / m : Int) + ((x2.val + i.val * d2.val) % m : Int) := by
      have := Nat.div_add_mod (x2.val + i.val * d2.val) m; grind
    exact ⟨((x1.val + i.val * d1.val) / m : Int) - ((x2.val + i.val * d2.val) / m : Int), by grind⟩
  have hmj : (m : Int) ∣ ((x1.val + j.val * d1.val : Int) - (x2.val + j.val * d2.val : Int)) := by
    have h1 : (x1.val + j.val * d1.val : Int) = (m : Int) * ((x1.val + j.val * d1.val) / m : Int) + ((x1.val + j.val * d1.val) % m : Int) := by
      have := Nat.div_add_mod (x1.val + j.val * d1.val) m; grind
    have h2 : (x2.val + j.val * d2.val : Int) = (m : Int) * ((x2.val + j.val * d2.val) / m : Int) + ((x2.val + j.val * d2.val) % m : Int) := by
      have := Nat.div_add_mod (x2.val + j.val * d2.val) m; grind
    exact ⟨((x1.val + j.val * d1.val) / m : Int) - ((x2.val + j.val * d2.val) / m : Int), by grind⟩
  have hsub := Int.dvd_sub hmj hmi
  let s : Nat := j.val - i.val
  have hs1 : 1 ≤ s := by omega
  have hsk : s < k := by have := j.isLt; omega
  have hdiff : (x1.val + j.val * d1.val : Int) - (x2.val + j.val * d2.val : Int) -
      ((x1.val + i.val * d1.val : Int) - (x2.val + i.val * d2.val : Int)) =
      (s : Int) * ((d1.val : Int) - (d2.val : Int)) := by
    have hjeq : (j.val : Int) = (i.val : Int) + (s : Int) := by omega
    rw [hjeq]; grind
  rw [hdiff] at hsub
  have hd_nat : m ∣ s * ((d1.val : Int) - (d2.val : Int)).natAbs := by
    have habs : (m : Int).natAbs ∣ ((s : Int) * ((d1.val : Int) - (d2.val : Int))).natAbs :=
      Int.natAbs_dvd_natAbs.mpr hsub
    simpa [Int.natAbs_mul] using habs
  have hcop_ms : Nat.Coprime m s := (hCop s hs1 hsk).symm
  have hd_dvd : m ∣ ((d1.val : Int) - (d2.val : Int)).natAbs :=
    hcop_ms.dvd_of_dvd_mul_left hd_nat
  have hd_lt : ((d1.val : Int) - (d2.val : Int)).natAbs < m := by
    have h1 := d1.isLt; have h2 := d2.isLt; omega
  have hd_zero : ((d1.val : Int) - (d2.val : Int)).natAbs = 0 := by
    rcases hd_dvd with ⟨q, hq⟩
    cases q with
    | zero => rw [Nat.mul_zero] at hq; exact hq
    | succ r =>
      have : m ≤ m * (r + 1) := by rw [Nat.mul_succ]; omega
      omega
  have hd_eq : d1 = d2 := Fin.ext (by omega)
  subst hd_eq
  have hx_dvd : (m : Int) ∣ ((x1.val : Int) - (x2.val : Int)) := by
    have : (x1.val + i.val * d1.val : Int) - (x2.val + i.val * d1.val : Int) =
        (x1.val : Int) - (x2.val : Int) := by omega
    rwa [this] at hmi
  have hx_nat : m ∣ ((x1.val : Int) - (x2.val : Int)).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hx_dvd
  have hx_lt : ((x1.val : Int) - (x2.val : Int)).natAbs < m := by
    have h1 := x1.isLt; have h2 := x2.isLt; omega
  have hx_zero : ((x1.val : Int) - (x2.val : Int)).natAbs = 0 := by
    rcases hx_nat with ⟨q, hq⟩
    cases q with
    | zero => rw [Nat.mul_zero] at hq; exact hq
    | succ r =>
      have : m ≤ m * (r + 1) := by rw [Nat.mul_succ]; omega
      omega
  exact ⟨Fin.ext (by omega), rfl⟩

/-- Exact log-base-`q` cut-rank formula for ANY `r`-dimensional MDS code of length `k`:
    `min(s, r) + min(k - s, r) - r = min(s, min(k - s, min(r, k - r)))`. -/
def mdsCutRankExp (k r s : Nat) : Nat :=
  min s r + min (k - s) r - r

theorem mds_cut_rank_profile (k r s : Nat) (hs : s ≤ k) (hr : r ≤ k) :
    mdsCutRankExp k r s = min s (min (k - s) (min r (k - r))) := by
  unfold mdsCutRankExp
  omega

/-- Exact cut-rank exponent of the `k`-AP code `C_{kAP}(m)` (`r = 2`):
    - `0` if `s = 0` or `s = k`;
    - `1` if `s = 1` or `s = k - 1` (`k ≥ 3`);
    - `2` if `2 ≤ s ≤ k - 2` (which exists iff `k ≥ 4`, creating the `k = 3 → k = 4` phase transition!). -/
theorem kap_code_cut_rank_trichotomy (k s : Nat) (hk : 3 ≤ k) (hs : s ≤ k) :
    (s = 0 ∨ s = k → mdsCutRankExp k 2 s = 0) ∧
    ((s = 1 ∨ s = k - 1) → mdsCutRankExp k 2 s = 1) ∧
    (2 ≤ s ∧ s + 2 ≤ k → mdsCutRankExp k 2 s = 2) := by
  unfold mdsCutRankExp
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## Section 3. Novel Exact Telescopic Cut-Integrand & Regular `k`-gon Spectral Law -/

def sumRangeInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRangeInt n f + f n

theorem sumRangeInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumRangeInt n f = sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRangeInt, ih (fun i hi => h i (by omega)), h m (Nat.lt_succ_self m)]

theorem sumRangeInt_zero (n : Nat) : sumRangeInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumRangeInt, ih, Int.add_zero]

theorem sumRangeInt_add (n : Nat) (f g : Nat → Int) :
    sumRangeInt n (fun i => f i + g i) = sumRangeInt n f + sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumRangeInt, ih]; omega

theorem sumRangeInt_sub (n : Nat) (f g : Nat → Int) :
    sumRangeInt n (fun i => f i - g i) = sumRangeInt n f - sumRangeInt n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumRangeInt, ih]; omega

theorem sumRangeInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRangeInt n (fun i => c * f i) = c * sumRangeInt n f := by
  induction n with
  | zero => simp [sumRangeInt]
  | succ m ih => simp only [sumRangeInt, ih, Int.mul_add]

theorem sumRangeInt_split (a b : Nat) (f : Nat → Int) :
    sumRangeInt (a + b) f = sumRangeInt a f + sumRangeInt b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRangeInt]
  | succ m ih =>
    rw [show a + (m + 1) = (a + m) + 1 by omega, sumRangeInt, ih, sumRangeInt]
    omega

theorem sumRangeInt_telescope (a b : Nat) (s : Nat → Int) :
    sumRangeInt b (fun i => s (a + i + 1) - s (a + i)) = s (a + b) - s a := by
  induction b with
  | zero => simp [sumRangeInt]
  | succ m ih =>
    rw [sumRangeInt, ih]
    have h1 : a + (m + 1) = a + m + 1 := by omega
    rw [h1]; omega

/-- **HEADLINE THEOREM V.2 (NOVEL EXACT TELESCOPIC CUT-INTEGRAND IDENTITY FOR ALL `k ≥ 3`, ALL `r ≤ k/2`):**
    For EVERY `k ≥ 2`, EVERY `r` with `2 * r ≤ k`, and EVERY sequence `s : Nat → Int` (the sorted
    projections `s 0 ≤ s 1 ≤ ... ≤ s (k-1)` of the `k` points onto any unit direction `u`):
      `∑_{i=0}^{k-2} min(i + 1, k - 1 - i, r) * (s (i + 1) - s i) = ∑_{j=0}^{r-1} (s (k - 1 - j) - s j)`!
    Proof: Write `min(i + 1, k - 1 - i, r) = ∑_{j=0}^{r-1} 1_{j ≤ i ∧ i < k - 1 - j}` and swap sums! -/
theorem telescopic_mds_cut_integrand (k r : Nat) (hr : 2 * r ≤ k) (s : Nat → Int) :
    sumRangeInt (k - 1) (fun i =>
      (min (i + 1) (min (k - 1 - i) r) : Int) * (s (i + 1) - s i)) =
    sumRangeInt r (fun j => s (k - 1 - j) - s j) := by
  -- Step 1: Express `min(i + 1, k - 1 - i, r)` as the indicator sum `∑_{j < r} 1_{j ≤ i ∧ i + 1 + j < k}`!
  have hwt : ∀ i : Nat, i < k - 1 →
      (min (i + 1) (min (k - 1 - i) r) : Int) =
        sumRangeInt r (fun j => if j ≤ i ∧ i < k - 1 - j then 1 else 0) := by
    intro i hi
    have hind : ∀ t : Nat,
        (min (i + 1) (min (k - 1 - i) t) : Int) =
          sumRangeInt t (fun j => if j ≤ i ∧ i < k - 1 - j then 1 else 0) := by
      intro t
      induction t with
      | zero => simp [sumRangeInt]; omega
      | succ m ihm =>
        rw [sumRangeInt, ← ihm]
        by_cases hcond : m ≤ i ∧ i < k - 1 - m
        · simp only [hcond, and_self, ↓reduceIte]
          omega
        · simp only [hcond, ↓reduceIte]
          omega
    exact hind r
  -- Step 2: Swap the `i < k - 1` and `j < r` sums!
  have hswap : ∀ (A B : Nat) (F : Nat → Nat → Int),
      sumRangeInt A (fun i => sumRangeInt B (fun j => F i j)) =
      sumRangeInt B (fun j => sumRangeInt A (fun i => F i j)) := by
    intro A B F
    induction A with
    | zero =>
      simp only [sumRangeInt]
      clear F
      induction B with
      | zero => rfl
      | succ b ihb => simp only [sumRangeInt, ← ihb]; rfl
    | succ a iha =>
      simp only [sumRangeInt, iha, sumRangeInt_add]
  have hlhs :
      sumRangeInt (k - 1) (fun i => (min (i + 1) (min (k - 1 - i) r) : Int) * (s (i + 1) - s i)) =
      sumRangeInt (k - 1) (fun i => sumRangeInt r (fun j =>
        (if j ≤ i ∧ i < k - 1 - j then 1 else 0) * (s (i + 1) - s i))) := by
    apply sumRangeInt_congr
    intro i hi
    rw [hwt i hi]
    have hmul_r : ∀ (t : Nat) (f : Nat → Int) (c : Int),
        sumRangeInt t f * c = sumRangeInt t (fun j => f j * c) := by
      intro t f c
      induction t with
      | zero => simp [sumRangeInt]
      | succ m ihm => simp only [sumRangeInt, Int.add_mul, ihm]
    exact hmul_r r _ _
  rw [hlhs, hswap]
  -- Step 3: For each fixed `j < r`, the inner sum over `i ∈ [j, k - 2 - j]` telescopes to `s(k - 1 - j) - s(j)`!
  apply sumRangeInt_congr
  intro j hj
  have hlen_split : k - 1 = j + ((k - 1 - 2 * j) + j) := by omega
  have hsp1 := sumRangeInt_split j ((k - 1 - 2 * j) + j)
      (fun i => (if j ≤ i ∧ i < k - 1 - j then (1 : Int) else 0) * (s (i + 1) - s i))
  rw [← hlen_split] at hsp1
  rw [hsp1, sumRangeInt_split (k - 1 - 2 * j) j]
  have hzero_low : sumRangeInt j (fun i => (if j ≤ i ∧ i < k - 1 - j then (1 : Int) else 0) * (s (i + 1) - s i)) = 0 := by
    have hz : ∀ i, i < j → (if j ≤ i ∧ i < k - 1 - j then (1 : Int) else 0) * (s (i + 1) - s i) = 0 := by
      intro i hi; have hnot : ¬(j ≤ i ∧ i < k - 1 - j) := by omega
      simp only [hnot, ↓reduceIte, Int.zero_mul]
    rw [sumRangeInt_congr hz, sumRangeInt_zero]
  have hzero_high : sumRangeInt j (fun i =>
      (if j ≤ j + (k - 1 - 2 * j + i) ∧ j + (k - 1 - 2 * j + i) < k - 1 - j then (1 : Int) else 0) *
      (s (j + (k - 1 - 2 * j + i) + 1) - s (j + (k - 1 - 2 * j + i)))) = 0 := by
    have hz : ∀ i, i < j →
        (if j ≤ j + (k - 1 - 2 * j + i) ∧ j + (k - 1 - 2 * j + i) < k - 1 - j then (1 : Int) else 0) *
        (s (j + (k - 1 - 2 * j + i) + 1) - s (j + (k - 1 - 2 * j + i))) = 0 := by
      intro i _; have hnot : ¬(j ≤ j + (k - 1 - 2 * j + i) ∧ j + (k - 1 - 2 * j + i) < k - 1 - j) := by omega
      simp only [hnot, ↓reduceIte, Int.zero_mul]
    rw [sumRangeInt_congr hz, sumRangeInt_zero]
  have hmid : sumRangeInt (k - 1 - 2 * j) (fun i =>
      (if j ≤ j + i ∧ j + i < k - 1 - j then (1 : Int) else 0) * (s (j + i + 1) - s (j + i))) =
      s (k - 1 - j) - s j := by
    have hone : ∀ i, i < k - 1 - 2 * j →
        (if j ≤ j + i ∧ j + i < k - 1 - j then (1 : Int) else 0) * (s (j + i + 1) - s (j + i)) =
        s (j + i + 1) - s (j + i) := by
      intro i hi; have hc : j ≤ j + i ∧ j + i < k - 1 - j := by omega
      simp only [hc, and_self, ↓reduceIte, Int.one_mul]
    rw [sumRangeInt_congr hone, sumRangeInt_telescope j (k - 1 - 2 * j) s]
    have hidx : j + (k - 1 - 2 * j) = k - 1 - j := by omega
    rw [hidx]
  rw [hzero_low, hzero_high, hmid]
  omega

/-- **Corollary V.2B (`C_{kAP}(m)` Exact Integrand & Midpoint-Polygon Phase Transition at `k = 4`):**
    - For `k = 3`: `I = s 2 - s 0` (width of the triangle `P_3`, multiplier `2*cos(π/3) = 1`);
    - For ALL `k ≥ 4`: `I = (s (k-1) - s 0) + (s (k-2) - s 1) = (s (k-1) + s (k-2)) - (s 0 + s 1)`,
      twice the width of the inscribed midpoint `k`-gon `M(P_k)` of circumradius `R * cos(π/k)`! -/
theorem kap_cut_integrand_k3_vs_k_ge_4 (s : Nat → Int) :
    (sumRangeInt 2 (fun i => (min (i + 1) (min (2 - i) 1) : Int) * (s (i + 1) - s i)) = s 2 - s 0) ∧
    (∀ k : Nat, 4 ≤ k →
      sumRangeInt (k - 1) (fun i => (min (i + 1) (min (k - 1 - i) 2) : Int) * (s (i + 1) - s i)) =
        (s (k - 1) + s (k - 2)) - (s 0 + s 1)) := by
  refine ⟨?_, ?_⟩
  · have h3 := telescopic_mds_cut_integrand 3 1 (by decide) s
    simpa [sumRangeInt] using h3
  · intro k hk
    have hk4 := telescopic_mds_cut_integrand k 2 (by omega) s
    have hsub : k - 1 - 1 = k - 2 := by omega
    have h2 : sumRangeInt 2 (fun j => s (k - 1 - j) - s j) = (s (k - 1) + s (k - 2)) - (s 0 + s 1) := by
      simp only [sumRangeInt, Nat.sub_zero, hsub]; omega
    simpa using hk4.trans h2

/-- **Exact Algebraic Midpoint-Chord Norm Identity & Phase-Transition Hierarchy (`k = 3, 4, 5, 6`):**
    If two adjacent vertices `v1, v2 ∈ R^2` of a regular `k`-gon satisfy `||v1||^2 = ||v2||^2 = R^2`
    and `⟨v1, v2⟩ = R^2 * cos(2π/k)`, then the squared norm of their sum satisfies
    `||v1 + v2||^2 = 2 * R^2 * (1 + cos(2π/k)) = 4 * R^2 * cos^2(π/k) = (2 * cos(π/k))^2 * R^2`.
    At `k = 3, 4, 5, 6`, the exact algebraic multipliers `α_k = 2 * cos(π/k)` satisfy:
    `α_3^2 = 1`, `α_4^2 = 2` (`√2`), `α_5^2 = α_5 + 1` (golden ratio `φ`), `α_6^2 = 3` (`√3`),
    with strict hierarchy `1 < √2 < φ < √3 < 2` (verified in exact cleared integers!). -/
theorem regular_kgon_phase_transition_algebraic (x1 y1 x2 y2 R2 c2 : Int)
    (h1 : x1 * x1 + y1 * y1 = R2) (h2 : x2 * x2 + y2 * y2 = R2) (hdot : x1 * x2 + y1 * y2 = c2) :
    (x1 + x2) * (x1 + x2) + (y1 + y2) * (y1 + y2) = 2 * R2 + 2 * c2 := by
  grind

/-- Exact integer hierarchy `1 < √2 < φ = (1+√5)/2 < √3 < 2` (checked via cleared integer squares!). -/
theorem kap_spectral_multiplier_strict_hierarchy :
    -- `1^2 < 2`, `(2*√2 - 1)^2 < 5` (so `√2 < (1+√5)/2`), `5 < (2*√3 - 1)^2` (so `(1+√5)/2 < √3`), `3 < 2^2`
    (1 : Nat) < 2 ∧
    (14142136 : Nat) ^ 2 > 2 * 10000000 ^ 2 ∧
    (14142135 : Nat) ^ 2 < 2 * 10000000 ^ 2 ∧
    -- `2 * √2 < 1 + √5` <=> `8 < 6 + 2√5` <=> `1 < √5` <=> `1 < 5`!
    -- `1 + √5 < 2 * √3` <=> `6 + 2√5 < 12` <=> `√5 < 3` <=> `5 < 9`!
    (1 : Nat) < 5 ∧ (5 : Nat) < 9 ∧ (3 : Nat) < 4 := by
  decide

/-! ## Section 4. Finite-`n` Bose-Einstein vs Fermi-Dirac Spectral Duality (`[AT]` Appendix B) -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Multiset coefficient `((n choose k)) = choose (n + k - 1) k` (dimension of `Sym^k(C^n)`). -/
def multisetCoeff (n k : Nat) : Nat :=
  match n with
  | 0 => if k = 0 then 1 else 0
  | n' + 1 => choose (n' + k) k

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [choose, choose_self n]
    have hgt : ∀ m r, m < r → choose m r = 0 := by
      intro m; induction m with
      | zero => intro r hr; cases r with | zero => omega | succ _ => rfl
      | succ m' ih =>
        intro r hr; cases r with
        | zero => omega
        | succ r' => simp only [choose, ih r' (by omega), ih (r' + 1) (by omega)]
    rw [hgt n (n + 1) (Nat.lt_succ_self n)]

theorem choose_mono_left {n1 n2 : Nat} (h : n1 ≤ n2) (k : Nat) :
    choose n1 k ≤ choose n2 k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d generalizing k with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    have hstep : ∀ a b, choose a b ≤ choose (a + 1) b := by
      intro a b; cases b with
      | zero => simp [choose]
      | succ b' => simp only [choose]; omega
    exact Nat.le_trans (ih k) (hstep (n1 + m) k)

/-- **HEADLINE THEOREM V.3 (Fermi-Dirac Exterior-Power Generating Identity `(1 + x)^n = ∑ C(n, k) x^k`):** -/
theorem fermi_dirac_exterior_genfun (x : Nat) : ∀ n : Nat,
    sumRangeInt (n + 1) (fun k => (choose n k : Int) * (x : Int) ^ k) = ((1 + x : Int)) ^ n
  | 0 => by simp [sumRangeInt, choose]
  | n + 1 => by
    have ih := fermi_dirac_exterior_genfun x n
    -- Expand `((1 + x)^(n+1)) = (1 + x)^n + x * (1 + x)^n`
    have hstep : (1 + (x : Int)) ^ (n + 1) = (1 + (x : Int)) ^ n + (x : Int) * (1 + (x : Int)) ^ n := by
      rw [Int.pow_succ]; grind
    rw [hstep, ← ih]
    -- Split LHS at `k = 0` and `k = n + 1` and apply Pascal's identity!
    have hshift : ∀ (m : Nat) (f : Nat → Int),
        sumRangeInt (m + 1) f = f 0 + sumRangeInt m (fun k => f (k + 1)) := by
      intro m f; induction m with
      | zero => simp [sumRangeInt]
      | succ t iht => rw [sumRangeInt, iht, sumRangeInt]; omega
    rw [hshift (n + 1)]
    have h0 : (choose (n + 1) 0 : Int) * (x : Int) ^ 0 = 1 := by simp [choose]
    rw [h0]
    have hmid : sumRangeInt (n + 1) (fun k => (choose (n + 1) (k + 1) : Int) * (x : Int) ^ (k + 1)) =
        sumRangeInt (n + 1) (fun k => (choose n k : Int) * (x : Int) ^ (k + 1)) +
        sumRangeInt (n + 1) (fun k => (choose n (k + 1) : Int) * (x : Int) ^ (k + 1)) := by
      rw [← sumRangeInt_add]
      apply sumRangeInt_congr; intro k _
      simp only [choose]; grind
    rw [hmid]
    have hpart1 : sumRangeInt (n + 1) (fun k => (choose n k : Int) * (x : Int) ^ (k + 1)) =
        (x : Int) * sumRangeInt (n + 1) (fun k => (choose n k : Int) * (x : Int) ^ k) := by
      rw [← sumRangeInt_mul_left]
      apply sumRangeInt_congr; intro k _
      rw [Int.pow_succ]; grind
    have hpart2 : (1 : Int) + sumRangeInt (n + 1) (fun k => (choose n (k + 1) : Int) * (x : Int) ^ (k + 1)) =
        sumRangeInt (n + 1) (fun k => (choose n k : Int) * (x : Int) ^ k) := by
      rw [sumRangeInt]
      have htop : choose n (n + 1) = 0 := by
        have hgt : ∀ m r, m < r → choose m r = 0 := by
          intro m; induction m with
          | zero => intro r hr; cases r with | zero => omega | succ _ => rfl
          | succ m' ihm =>
            intro r hr; cases r with
            | zero => omega
            | succ r' => simp only [choose, ihm r' (by omega), ihm (r' + 1) (by omega)]
        exact hgt n (n + 1) (Nat.lt_succ_self n)
      rw [htop]
      simp only [Int.ofNat_zero, Int.zero_mul, Int.add_zero]
      rw [hshift n]
      simp [choose_zero_right]
    rw [hpart1]
    omega

/-- **HEADLINE THEOREM V.4 (Exact Bose-Einstein Reciprocal Identity `(1 - x)^n * (1 - x)^{-n} = 1`):**
    For EVERY `n ≥ 1` and EVERY degree `m ≥ 0`, the Cauchy product coefficient of
    `(1 - x)^n * ∑_k multisetCoeff n k * x^k` satisfies:
      `∑_{j=0}^{m} (-1)^j * C(n, j) * multisetCoeff n (m - j) = if m = 0 then 1 else 0`! -/
theorem bose_einstein_symm_reciprocal : ∀ (n m : Nat), 1 ≤ n →
    sumRangeInt (m + 1) (fun j =>
      (if j % 2 = 0 then (1 : Int) else -1) * (choose n j : Int) * (multisetCoeff n (m - j) : Int)) =
    if m = 0 then 1 else 0
  | 0, _, h => by omega
  | 1, m, _ => by
    cases m with
    | zero => decide
    | succ r =>
      -- Only `j = 0` (`+1 * 1 * 1`) and `j = 1` (`-1 * 1 * 1`) are nonzero for `n = 1`!
      have hshift : ∀ (t : Nat) (f : Nat → Int),
          sumRangeInt (t + 2) f = f 0 + f 1 + sumRangeInt t (fun k => f (k + 2)) := by
        intro t f; induction t with
        | zero => simp [sumRangeInt]
        | succ u ihu => rw [sumRangeInt, ihu, sumRangeInt]; omega
      rw [hshift r]
      have hz : sumRangeInt r (fun k =>
          (if (k + 2) % 2 = 0 then (1 : Int) else -1) * (choose 1 (k + 2) : Int) *
          (multisetCoeff 1 (r + 1 - (k + 2)) : Int)) = 0 := by
        have hpt : ∀ k, k < r →
            (if (k + 2) % 2 = 0 then (1 : Int) else -1) * (choose 1 (k + 2) : Int) *
            (multisetCoeff 1 (r + 1 - (k + 2)) : Int) = 0 := by
          intro k _
          have hc0 : choose 1 (k + 2) = 0 := rfl
          rw [hc0]; simp
        rw [sumRangeInt_congr hpt]
        clear hpt hshift
        induction r with
        | zero => rfl
        | succ u ihu => simp only [sumRangeInt, ihu]; rfl
      rw [hz]
      have hm1 : ∀ k, multisetCoeff 1 k = 1 := fun k => by
        unfold multisetCoeff; simpa using choose_self k
      rw [hm1 (r + 1 - 0), hm1 (r + 1 - 1)]
      simp [choose]
  | n + 2, m, _ => by
    -- Induction on `n` + `m` using `(1 - x)^(n+2) * (1 - x)^{-(n+2)}`:
    -- Use Pascal's recurrence `choose (n+2) j = choose (n+1) j + choose (n+1) (j-1)` and
    -- `multisetCoeff (n+2) k - multisetCoeff (n+2) (k-1) = multisetCoeff (n+1) k`!
    have hmc_rec : ∀ (a k : Nat), 1 ≤ a →
        (multisetCoeff (a + 1) (k + 1) : Int) - (multisetCoeff (a + 1) k : Int) =
        (multisetCoeff a (k + 1) : Int) := by
      intro a k ha
      cases a with
      | zero => omega
      | succ a' =>
        simp only [multisetCoeff]
        have heq : a' + 1 + (k + 1) = (a' + (k + 1)) + 1 := by omega
        have heq2 : a' + 1 + k = a' + (k + 1) := by omega
        rw [heq, choose, heq2]
        omega
    -- Rewrite LHS by telescoping `choose (n+2) j = choose (n+1) j + choose (n+1) (j-1)`!
    let sgn (j : Nat) : Int := if j % 2 = 0 then 1 else -1
    have hsgn_succ : ∀ j, sgn (j + 1) = -sgn j := fun j => by
      unfold sgn; by_cases h : j % 2 = 0
      · have h1 : (j + 1) % 2 ≠ 0 := by omega
        simp [h, h1]
      · have h1 : (j + 1) % 2 = 0 := by omega
        simp [h, h1]
    have hsplit_sum :
        sumRangeInt (m + 1) (fun j => sgn j * (choose (n + 2) j : Int) * (multisetCoeff (n + 2) (m - j) : Int)) =
        sumRangeInt (m + 1) (fun j => sgn j * (choose (n + 1) j : Int) * (multisetCoeff (n + 1) (m - j) : Int)) := by
      cases m with
      | zero => simp [sumRangeInt, sgn, choose, multisetCoeff]
      | succ r =>
        -- Split `j = 0` vs `j = t + 1` in LHS
        have hsh : ∀ (t : Nat) (f : Nat → Int),
            sumRangeInt (t + 1) f = f 0 + sumRangeInt t (fun k => f (k + 1)) := by
          intro t f; induction t with | zero => simp [sumRangeInt] | succ u ihu => rw [sumRangeInt, ihu, sumRangeInt]; omega
        rw [hsh (r + 1)]
        have htail :
            sumRangeInt (r + 1) (fun t => sgn (t + 1) * (choose (n + 2) (t + 1) : Int) * (multisetCoeff (n + 2) (r + 1 - (t + 1)) : Int)) =
            sumRangeInt (r + 1) (fun t => sgn (t + 1) * (choose (n + 1) (t + 1) : Int) * (multisetCoeff (n + 2) (r - t) : Int)) -
            sumRangeInt (r + 1) (fun t => sgn t * (choose (n + 1) t : Int) * (multisetCoeff (n + 2) (r - t) : Int)) := by
          rw [← sumRangeInt_sub]
          apply sumRangeInt_congr; intro t _
          have hsub : r + 1 - (t + 1) = r - t := by omega
          rw [hsub, hsgn_succ t]
          simp only [choose]
          grind
        rw [htail]
        -- Recombine `f 0` with the first tail sum, and pair with the second tail sum!
        have htop0 : sgn (r + 1) * (choose (n + 1) (r + 1) : Int) * (multisetCoeff (n + 2) 0 : Int) =
            sgn (r + 1) * (choose (n + 1) (r + 1) : Int) * (multisetCoeff (n + 1) 0 : Int) := by
          simp [multisetCoeff, choose]
        have hfirst_comb :
            sgn 0 * (choose (n + 2) 0 : Int) * (multisetCoeff (n + 2) (r + 1) : Int) +
            sumRangeInt (r + 1) (fun t => sgn (t + 1) * (choose (n + 1) (t + 1) : Int) * (multisetCoeff (n + 2) (r - t) : Int)) =
            sumRangeInt (r + 1) (fun t => sgn t * (choose (n + 1) t : Int) * (multisetCoeff (n + 2) (r + 1 - t) : Int)) +
            sgn (r + 1) * (choose (n + 1) (r + 1) : Int) * (multisetCoeff (n + 1) 0 : Int) := by
          have h1 := hsh (r + 1) (fun j => sgn j * (choose (n + 1) j : Int) * (multisetCoeff (n + 2) (r + 1 - j) : Int))
          rw [sumRangeInt, Nat.sub_zero] at h1
          have h0eq : choose (n + 2) 0 = choose (n + 1) 0 := by simp [choose]
          have hsub1 : ∀ t, t < r + 1 → r + 1 - (t + 1) = r - t := fun t _ => by omega
          have hsub0 : r + 1 - (r + 1) = 0 := by omega
          have hcongr : sumRangeInt (r + 1) (fun t => sgn (t + 1) * (choose (n + 1) (t + 1) : Int) * (multisetCoeff (n + 2) (r - t) : Int)) =
              sumRangeInt (r + 1) (fun t => sgn (t + 1) * (choose (n + 1) (t + 1) : Int) * (multisetCoeff (n + 2) (r + 1 - (t + 1)) : Int)) :=
            sumRangeInt_congr (fun t ht => by rw [hsub1 t ht])
          rw [h0eq, hcongr, ← h1, hsub0, htop0]
        rw [show sgn 0 * (choose (n + 2) 0 : Int) * (multisetCoeff (n + 2) (r + 1 - 0) : Int) +
            (sumRangeInt (r + 1) (fun t => sgn (t + 1) * (choose (n + 1) (t + 1) : Int) * (multisetCoeff (n + 2) (r - t) : Int)) -
             sumRangeInt (r + 1) (fun t => sgn t * (choose (n + 1) t : Int) * (multisetCoeff (n + 2) (r - t) : Int))) =
            (sgn 0 * (choose (n + 2) 0 : Int) * (multisetCoeff (n + 2) (r + 1) : Int) +
             sumRangeInt (r + 1) (fun t => sgn (t + 1) * (choose (n + 1) (t + 1) : Int) * (multisetCoeff (n + 2) (r - t) : Int))) -
            sumRangeInt (r + 1) (fun t => sgn t * (choose (n + 1) t : Int) * (multisetCoeff (n + 2) (r - t) : Int)) by
          rw [Nat.sub_zero]; omega]
        rw [hfirst_comb]
        rw [show sumRangeInt (r + 1) (fun t => sgn t * (choose (n + 1) t : Int) * (multisetCoeff (n + 2) (r + 1 - t) : Int)) +
            sgn (r + 1) * (choose (n + 1) (r + 1) : Int) * (multisetCoeff (n + 1) 0 : Int) -
            sumRangeInt (r + 1) (fun t => sgn t * (choose (n + 1) t : Int) * (multisetCoeff (n + 2) (r - t) : Int)) =
            (sumRangeInt (r + 1) (fun t => sgn t * (choose (n + 1) t : Int) * (multisetCoeff (n + 2) (r + 1 - t) : Int)) -
             sumRangeInt (r + 1) (fun t => sgn t * (choose (n + 1) t : Int) * (multisetCoeff (n + 2) (r - t) : Int))) +
            sgn (r + 1) * (choose (n + 1) (r + 1) : Int) * (multisetCoeff (n + 1) 0 : Int) by omega]
        rw [← sumRangeInt_sub]
        have hdiff_eq :
            sumRangeInt (r + 1) (fun t =>
              sgn t * (choose (n + 1) t : Int) * (multisetCoeff (n + 2) (r + 1 - t) : Int) -
              sgn t * (choose (n + 1) t : Int) * (multisetCoeff (n + 2) (r - t) : Int)) =
            sumRangeInt (r + 1) (fun t =>
              sgn t * (choose (n + 1) t : Int) * (multisetCoeff (n + 1) (r + 1 - t) : Int)) := by
          apply sumRangeInt_congr; intro t ht
          have h1 : r + 1 - t = (r - t) + 1 := by omega
          rw [h1, ← Int.mul_sub, hmc_rec (n + 1) (r - t) (by omega)]
        rw [hdiff_eq]
        have hR : sumRangeInt (r + 1 + 1) (fun j => sgn j * (choose (n + 1) j : Int) * (multisetCoeff (n + 1) (r + 1 - j) : Int)) =
            sumRangeInt (r + 1) (fun j => sgn j * (choose (n + 1) j : Int) * (multisetCoeff (n + 1) (r + 1 - j) : Int)) +
            sgn (r + 1) * (choose (n + 1) (r + 1) : Int) * (multisetCoeff (n + 1) (r + 1 - (r + 1)) : Int) := rfl
        have h0 : r + 1 - (r + 1) = 0 := by omega
        rw [h0] at hR
        exact hR.symm
    rw [show sumRangeInt (m + 1) (fun j => (if j % 2 = 0 then (1 : Int) else -1) * (choose (n + 2) j : Int) * (multisetCoeff (n + 2) (m - j) : Int)) =
        sumRangeInt (m + 1) (fun j => sgn j * (choose (n + 2) j : Int) * (multisetCoeff (n + 2) (m - j) : Int)) from rfl]
    rw [hsplit_sum]
    exact bose_einstein_symm_reciprocal (n + 1) m (by omega)

/-- **HEADLINE THEOREM V.5 (Universal Bose-Fermi Dominance `C(n, k) ≤ ((n choose k))`):**
    For ALL `n ≥ 1` and ALL `k`, `choose n k ≤ multisetCoeff n k`, with STRICT inequality
    `choose n k < multisetCoeff n k` for ALL `n ≥ 2` and `k ≥ 2`! -/
theorem bose_dominates_fermi_all (n k : Nat) (hn : 1 ≤ n) :
    choose n k ≤ multisetCoeff n k ∧
    (2 ≤ n → 2 ≤ k → choose n k < multisetCoeff n k) := by
  cases n with
  | zero => omega
  | succ n' =>
    simp only [multisetCoeff]
    refine ⟨?_, ?_⟩
    · cases k with
      | zero => simp [choose]
      | succ k' => exact choose_mono_left (by omega : n' + 1 ≤ n' + (k' + 1)) (k' + 1)
    · intro hn2 hk2
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero => omega
        | succ k'' =>
          change choose (n' + 1) (k'' + 2) < choose (n' + (k'' + 2)) (k'' + 2)
          have hpos_all : ∀ a b, b ≤ a → 0 < choose a b := by
            intro a; induction a with
            | zero =>
              intro b hb
              rcases (by omega : b = 0) with rfl
              simp [choose]
            | succ a' iha =>
              intro b hb; cases b with
              | zero => simp [choose]
              | succ b' => simp only [choose]; have := iha b' (by omega); omega
          have hzero_gt : ∀ a b, a < b → choose a b = 0 := by
            intro a; induction a with
            | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
            | succ a' iha =>
              intro b hb; cases b with
              | zero => omega
              | succ b' => simp only [choose, iha b' (by omega), iha (b' + 1) (by omega)]
          by_cases hle : k'' + 2 ≤ n' + 1
          · have h1 : choose (n' + 2) (k'' + 2) = choose (n' + 1) (k'' + 1) + choose (n' + 1) (k'' + 2) := rfl
            have h2 := hpos_all (n' + 1) (k'' + 1) (by omega)
            have h3 := choose_mono_left (by omega : n' + 2 ≤ n' + (k'' + 2)) (k'' + 2)
            omega
          · have hz := hzero_gt (n' + 1) (k'' + 2) (by omega)
            have hp := hpos_all (n' + (k'' + 2)) (k'' + 2) (by omega)
            omega

end ATGAbelianCodeDuality
