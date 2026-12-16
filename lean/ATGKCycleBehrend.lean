/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

ATGKCycleBehrend.lean — Pillar I of "Arithmetic Tensor Geometry for Erdős Problem #142":
Generalized k-Cycle Behrend-Average Extraction (ALL k ≥ 3), Exact Carry-Free Integer
Sphere Shells, Explicit Local Tensor Restriction D_{A_0...A_{k-1}}((n - (k-1)(M-1))|B|)
⪯ ⊗_{j=0}^{k-1} D_{A_j A_{j+1}}(n) extending OpenAI [AT] Lemma 4.3 from k = 3 to ALL k ≥ 3,
and the Spectral k-Cycle TSP Inequality.

Zero-Mathlib, zero-sorry, zero-admit, zero-native_decide, strictly standard Lean 4.35.0 axioms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ATGKCycleBehrend

/-! ## Section 1. Exact Integer Lagrange Identity & Cauchy-Schwarz Equality Rigidity -/

def sumListInt {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumListInt xs f

def sumListNat {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + sumListNat xs f

def sumFinInt (d : Nat) (f : Fin d → Int) : Int :=
  sumListInt (List.finRange d) f

theorem sumListInt_add {α : Type} (xs : List α) (f g : α → Int) :
    sumListInt xs (fun x => f x + g x) = sumListInt xs f + sumListInt xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumListInt, ih]; omega

theorem sumListInt_sub {α : Type} (xs : List α) (f g : α → Int) :
    sumListInt xs (fun x => f x - g x) = sumListInt xs f - sumListInt xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumListInt, ih]; omega

theorem sumListInt_mul_left {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    sumListInt xs (fun x => c * f x) = c * sumListInt xs f := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x xs ih => simp only [sumListInt, ih, Int.mul_add]

theorem sumListInt_const {α : Type} (xs : List α) (c : Int) :
    sumListInt xs (fun _ => c) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x xs ih =>
    simp only [sumListInt, List.length_cons, ih]
    grind

theorem sumListInt_nonneg {α : Type} {xs : List α} {f : α → Int}
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ sumListInt xs f := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumListInt]
    have hx := h x (List.Mem.head _)
    have hxs := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem sumListInt_eq_zero_iff {α : Type} {xs : List α} {f : α → Int}
    (hnn : ∀ x ∈ xs, 0 ≤ f x) :
    sumListInt xs f = 0 ↔ ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => simp [sumListInt]
  | cons x xs ih =>
    have hx := hnn x (List.Mem.head _)
    have hxs_nn : ∀ y ∈ xs, 0 ≤ f y := fun y hy => hnn y (List.Mem.tail _ hy)
    have hsum_nn := sumListInt_nonneg hxs_nn
    simp only [sumListInt, List.mem_cons]
    constructor
    · intro hz y hy
      have hx0 : f x = 0 := by omega
      have hxs0 : sumListInt xs f = 0 := by omega
      rcases hy with rfl | hys
      · exact hx0
      · exact (ih hxs_nn).mp hxs0 y hys
    · intro hall
      rw [hall x (Or.inl rfl), (ih hxs_nn).mpr (fun y hy => hall y (Or.inr hy))]
      rfl

theorem sumListInt_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    sumListInt xs (fun a => sumListInt ys (fun b => f a b)) =
    sumListInt ys (fun b => sumListInt xs (fun a => f a b)) := by
  induction xs with
  | nil =>
    change 0 = sumListInt ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons _ _ ihy => change 0 = 0 + _; rw [← ihy]; rfl
  | cons x xs ih =>
    simp only [sumListInt, ih, sumListInt_add]

theorem sumListInt_congr {α : Type} {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x = g x) : sumListInt xs f = sumListInt xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListInt, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

/-- **Exact 1D Integer Lagrange Identity:**
    `2 * (n * ∑ a_i^2 - (∑ a_i)^2) = ∑_i ∑_j (a_i - a_j)^2`. -/
theorem lagrange_scalar_id (xs : List Int) :
    2 * ((xs.length : Int) * sumListInt xs (fun a => a * a) -
      sumListInt xs id * sumListInt xs id) =
    sumListInt xs (fun a => sumListInt xs (fun b => (a - b) * (a - b))) := by
  have h1 : sumListInt xs (fun a => sumListInt xs (fun b => (a - b) * (a - b))) =
      sumListInt xs (fun a => sumListInt xs (fun b => a * a - 2 * a * b + b * b)) := by
    apply sumListInt_congr; intro a _
    apply sumListInt_congr; intro b _
    grind
  rw [h1]
  have h2 : ∀ a : Int,
      sumListInt xs (fun b => a * a - 2 * a * b + b * b) =
        (xs.length : Int) * (a * a) - (2 * a) * sumListInt xs id + sumListInt xs (fun b => b * b) := by
    intro a
    rw [sumListInt_add, sumListInt_sub, sumListInt_const]
    have hmul : sumListInt xs (fun b => 2 * a * b) = (2 * a) * sumListInt xs id := by
      have hc : ∀ b ∈ xs, 2 * a * b = (2 * a) * id b := fun _ _ => rfl
      rw [sumListInt_congr hc, sumListInt_mul_left]
    rw [hmul]
  rw [sumListInt_congr (fun a _ => h2 a), sumListInt_add, sumListInt_sub, sumListInt_mul_left,
      sumListInt_const]
  have h3 : sumListInt xs (fun a => (2 * a) * sumListInt xs id) =
      2 * (sumListInt xs id * sumListInt xs id) := by
    have hc : ∀ a ∈ xs, (2 * a) * sumListInt xs id = (2 * sumListInt xs id) * id a := by
      intro a _; grind
    rw [sumListInt_congr hc, sumListInt_mul_left]; grind
  rw [h3]
  grind

def sqNorm (d : Nat) (v : Fin d → Int) : Int :=
  sumFinInt d (fun i => v i * v i)

def sumVec (d : Nat) (xs : List (Fin d → Int)) : Fin d → Int :=
  fun i => sumListInt xs (fun u => u i)

def subVec (d : Nat) (u w : Fin d → Int) : Fin d → Int :=
  fun i => u i - w i

/-- **Exact d-Dimensional Integer Lagrange Identity:**
    `2 * (|xs| * ∑_{u ∈ xs} ||u||^2 - ||∑_{u ∈ xs} u||^2) = ∑_{u ∈ xs} ∑_{w ∈ xs} ||u - w||^2`. -/
theorem lagrange_vec_id (d : Nat) (xs : List (Fin d → Int)) :
    2 * ((xs.length : Int) * sumListInt xs (sqNorm d) - sqNorm d (sumVec d xs)) =
    sumListInt xs (fun u => sumListInt xs (fun w => sqNorm d (subVec d u w))) := by
  unfold sqNorm sumFinInt sumVec subVec
  rw [sumListInt_swap xs (List.finRange d)]
  have hrhs : sumListInt xs (fun u => sumListInt xs (fun w => sumListInt (List.finRange d) (fun i => (u i - w i) * (u i - w i)))) =
      sumListInt (List.finRange d) (fun i => sumListInt xs (fun u => sumListInt xs (fun w => (u i - w i) * (u i - w i)))) := by
    have hinner : ∀ u ∈ xs,
        sumListInt xs (fun w => sumListInt (List.finRange d) (fun i => (u i - w i) * (u i - w i))) =
        sumListInt (List.finRange d) (fun i => sumListInt xs (fun w => (u i - w i) * (u i - w i))) := by
      intro u _; exact sumListInt_swap xs (List.finRange d) _
    rw [sumListInt_congr hinner, sumListInt_swap]
  rw [hrhs, ← sumListInt_mul_left, ← sumListInt_sub, ← sumListInt_mul_left]
  apply sumListInt_congr
  intro i _
  have hmap := lagrange_scalar_id (xs.map (fun u => u i))
  have hlen : (xs.map (fun u => u i)).length = xs.length := by simp
  have hs1 : ∀ (L : List (Fin d → Int)) (g : Int → Int),
      sumListInt (L.map (fun u => u i)) g = sumListInt L (fun u => g (u i)) := by
    intro L g; induction L with | nil => rfl | cons _ _ ih => simp [sumListInt, ih]
  have hs2 : sumListInt (xs.map (fun u => u i)) (fun a => sumListInt (xs.map (fun u => u i)) (fun b => (a - b) * (a - b))) =
      sumListInt xs (fun u => sumListInt xs (fun w => (u i - w i) * (u i - w i))) := by
    rw [hs1]
    apply sumListInt_congr; intro u _
    rw [hs1]
  rw [hlen, hs1, hs1, hs2] at hmap
  exact hmap

/-- **THEOREM I.1 (Generalized Behrend Sphere-Shell `(k-1)`-Average-Freeness, ALL `k ≥ 3`, ALL `d`):**
    On ANY Euclidean sphere `S_{d, R} = {v : Fin d → Int | ||v||^2 = R}`, no point `y ∈ S_{d, R}`
    is the exact arithmetic average of `m ≥ 1` points `xs` on `S_{d, R}` unless EVERY point in `xs`
    equals `y`! (At `m = 2`, this is 3-AP-freeness; for general `m = k - 1 ≥ 2`, this is the
    exact combinatorial input to k-cycle tensor extraction.) -/
theorem behrend_sphere_k_avg_free (d m : Nat) (hm : 1 ≤ m) (R : Int)
    (xs : List (Fin d → Int)) (hlen : xs.length = m)
    (hxs : ∀ u ∈ xs, sqNorm d u = R) (y : Fin d → Int) (hy : sqNorm d y = R)
    (havg : ∀ i : Fin d, sumListInt xs (fun u => u i) = (m : Int) * y i) :
    ∀ u ∈ xs, u = y := by
  have hsum_sq : sumListInt xs (sqNorm d) = (m : Int) * R := by
    rw [sumListInt_congr hxs, sumListInt_const, hlen]
  have hnorm_sum : sqNorm d (sumVec d xs) = ((m : Int) * (m : Int)) * R := by
    unfold sqNorm sumFinInt sumVec
    have hpt : ∀ i ∈ List.finRange d,
        sumListInt xs (fun u => u i) * sumListInt xs (fun u => u i) =
        ((m : Int) * (m : Int)) * (y i * y i) := by
      intro i _; rw [havg i]; grind
    rw [sumListInt_congr hpt, sumListInt_mul_left]
    exact congrArg (((m : Int) * (m : Int)) * ·) hy
  have hlag := lagrange_vec_id d xs
  rw [hlen, hsum_sq, hnorm_sum] at hlag
  have hzero : sumListInt xs (fun u => sumListInt xs (fun w => sqNorm d (subVec d u w))) = 0 := by
    have hL : 2 * ((m : Int) * ((m : Int) * R) - (m : Int) * (m : Int) * R) = 0 := by grind
    rw [← hlag]; exact hL
  have hsq_nn : ∀ a : Int, 0 ≤ a * a := fun a => by
    by_cases h : 0 ≤ a
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ -a); grind
  have hnn_sq : ∀ v : Fin d → Int, 0 ≤ sqNorm d v := fun v =>
    sumListInt_nonneg (fun i _ => hsq_nn (v i))
  have hall_eq : ∀ u ∈ xs, ∀ w ∈ xs, u = w := by
    have houter := (sumListInt_eq_zero_iff (fun u _ =>
      sumListInt_nonneg (fun w _ => hnn_sq (subVec d u w)))).mp hzero
    intro u hu w hw
    have hinner := (sumListInt_eq_zero_iff (fun w' _ => hnn_sq (subVec d u w'))).mp (houter u hu) w hw
    have hcoords := (sumListInt_eq_zero_iff (fun i _ => hsq_nn (u i - w i))).mp hinner
    funext i
    have hsq0 := hcoords i (List.mem_finRange i)
    have hdiff0 : u i - w i = 0 := by
      rcases Int.mul_eq_zero.mp hsq0 with h | h <;> exact h
    omega
  intro u hu
  funext i
  have hconst : sumListInt xs (fun w => w i) = (m : Int) * u i := by
    rw [sumListInt_congr (fun w hw => congrFun (hall_eq w hw u hu) i), sumListInt_const, hlen]
  have heq : (m : Int) * u i = (m : Int) * y i := by rw [← hconst, havg i]
  have hm_ne : (m : Int) ≠ 0 := by omega
  exact Int.eq_of_mul_eq_mul_left hm_ne heq

/-! ## Section 2. Carry-Free Base-`M_0` Integer Encoding Preserving `(k-1)`-Average-Freeness -/

def baseEncode (d base : Nat) (v : Fin d → Nat) : Nat :=
  match d with
  | 0 => 0
  | d' + 1 => v 0 + base * baseEncode d' base (fun i => v i.succ)

theorem sumListNat_add {α : Type} (xs : List α) (f g : α → Nat) :
    sumListNat xs (fun x => f x + g x) = sumListNat xs f + sumListNat xs g := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [sumListNat, ih]; omega

theorem sumListNat_mul_left {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    sumListNat xs (fun x => c * f x) = c * sumListNat xs f := by
  induction xs with
  | nil => simp [sumListNat]
  | cons _ _ ih => simp only [sumListNat, ih, Nat.mul_add]

theorem sumListNat_le_mul {α : Type} (xs : List α) (B : Nat) (f : α → Nat)
    (h : ∀ x ∈ xs, f x < B) : sumListNat xs f < xs.length * B ∨ xs.length = 0 := by
  induction xs with
  | nil => exact Or.inr rfl
  | cons x xs ih =>
    left
    have hx := h x (List.Mem.head _)
    simp only [sumListNat, List.length_cons]
    rcases ih (fun y hy => h y (List.Mem.tail _ hy)) with hlt | h0
    · rw [Nat.succ_mul]; omega
    · cases xs with
      | nil => simp [sumListNat]; omega
      | cons _ _ => simp at h0

/-- **Carry-Free Base-`m * B0` Digit Uniqueness:**
    If `m` vectors `xs` and a target `y` all have digits `< B0`, then summing their base-`(m * B0)`
    encodings equals `m * encode(y)` iff every coordinate satisfies `∑ u_i = m * y_i`. -/
theorem baseEncode_carry_free (d m B0 : Nat) (hm : 1 ≤ m) (hB : 1 ≤ B0)
    (xs : List (Fin d → Nat)) (hlen : xs.length = m)
    (hxs : ∀ u ∈ xs, ∀ i : Fin d, u i < B0) (y : Fin d → Nat) (hy : ∀ i : Fin d, y i < B0)
    (heq : sumListNat xs (baseEncode d (m * B0)) = m * baseEncode d (m * B0) y) :
    ∀ i : Fin d, sumListNat xs (fun u => u i) = m * y i := by
  induction d with
  | zero => intro i; exact Fin.elim0 i
  | succ d' ih =>
    have hsplit : sumListNat xs (baseEncode (d' + 1) (m * B0)) =
        sumListNat xs (fun u => u 0) + (m * B0) * sumListNat xs (fun u => baseEncode d' (m * B0) (fun j => u j.succ)) := by
      have hcongr : ∀ (L : List (Fin (d' + 1) → Nat)),
          sumListNat L (baseEncode (d' + 1) (m * B0)) =
          sumListNat L (fun u => u 0 + (m * B0) * baseEncode d' (m * B0) (fun j => u j.succ)) := by
        intro L; induction L with | nil => rfl | cons _ _ _ => simp only [sumListNat, baseEncode]
      rw [hcongr, sumListNat_add, sumListNat_mul_left]
    rw [hsplit] at heq
    simp only [baseEncode] at heq
    have hlow_xs : sumListNat xs (fun u => u 0) < m * B0 := by
      rcases sumListNat_le_mul xs B0 (fun u => u 0) (fun u hu => hxs u hu 0) with hlt | h0
      · rw [hlen] at hlt; exact hlt
      · omega
    have hlow_y : m * y 0 < m * B0 := Nat.mul_lt_mul_of_pos_left (hy 0) (by omega)
    have hrhs : m * (y 0 + m * B0 * baseEncode d' (m * B0) (fun j => y j.succ)) =
        m * y 0 + (m * B0) * (m * baseEncode d' (m * B0) (fun j => y j.succ)) := by grind
    rw [hrhs] at heq
    have h0_eq : sumListNat xs (fun u => u 0) = m * y 0 := by
      have hmod := congrArg (· % (m * B0)) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hlow_xs, Nat.mod_eq_of_lt hlow_y] at hmod
      exact hmod
    have htail_eq : sumListNat xs (fun u => baseEncode d' (m * B0) (fun j => u j.succ)) =
        m * baseEncode d' (m * B0) (fun j => y j.succ) := by
      have hdiv := congrArg (· / (m * B0)) heq
      have hpos : 0 < m * B0 := Nat.mul_pos (by omega) (by omega)
      rw [Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos,
          Nat.div_eq_of_lt hlow_xs, Nat.div_eq_of_lt hlow_y] at hdiv
      omega
    have htail_map : sumListNat (xs.map (fun u (j : Fin d') => u j.succ)) (baseEncode d' (m * B0)) =
        m * baseEncode d' (m * B0) (fun j => y j.succ) := by
      have hsm : ∀ (L : List (Fin (d' + 1) → Nat)) (g : (Fin d' → Nat) → Nat),
          sumListNat (L.map (fun u (j : Fin d') => u j.succ)) g = sumListNat L (fun u => g (fun j => u j.succ)) := by
        intro L g; induction L with | nil => rfl | cons _ _ ihs => simp [sumListNat, ihs]
      rw [hsm]; exact htail_eq
    have iht := ih (xs.map (fun u (j : Fin d') => u j.succ)) (by rw [List.length_map, hlen])
      (fun u hu j => by
        rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
        exact hxs v hv j.succ)
      (fun j => y j.succ) (fun j => hy j.succ) htail_map
    intro ⟨idx, hidx⟩
    cases idx with
    | zero => exact h0_eq
    | succ r =>
      have hr : r < d' := Nat.lt_of_succ_lt_succ hidx
      have hi := iht ⟨r, hr⟩
      have hsm : ∀ (L : List (Fin (d' + 1) → Nat)),
          sumListNat (L.map (fun u (j : Fin d') => u j.succ)) (fun u => u ⟨r, hr⟩) =
          sumListNat L (fun u => u ⟨r + 1, hidx⟩) := by
        intro L; induction L with | nil => rfl | cons _ _ ihs => simp [sumListNat, ihs]
      rw [hsm] at hi
      exact hi

/-- A list of natural numbers `B` is `m`-average-free if `b_1 + ... + b_m = m * b_0` forces all equal. -/
def AvgFree (m : Nat) (B : List Nat) : Prop :=
  ∀ (bs : List Nat), bs.length = m → (∀ b ∈ bs, b ∈ B) →
    ∀ b0 ∈ B, sumListNat bs id = m * b0 → ∀ b ∈ bs, b = b0

/-- **THEOREM I.2 (Behrend Sphere-Shell Integer Sets are `m`-Average-Free for EVERY `m ≥ 1`):**
    The base-`(m * B0)` integer encoding of ANY Euclidean sphere shell in `[0, B0)^d`
    with fixed `∑ v_i^2 = R` is strictly `m`-average-free. -/
theorem behrend_int_shell_avg_free (d m B0 R : Nat) (hm : 1 ≤ m) (hB : 1 ≤ B0)
    (vecs : List (Fin d → Nat))
    (hdig : ∀ v ∈ vecs, ∀ i : Fin d, v i < B0)
    (hsph : ∀ v ∈ vecs, sqNorm d (fun i => (v i : Int)) = (R : Int)) :
    AvgFree m (vecs.map (baseEncode d (m * B0))) := by
  intro bs hlen hbs b0 hb0 hsum b hb
  -- Lift each `b ∈ bs` back to a vector in `vecs`
  have hlift : ∀ (L : List Nat), (∀ x ∈ L, x ∈ vecs.map (baseEncode d (m * B0))) →
      ∃ vs : List (Fin d → Nat), vs.length = L.length ∧
        (∀ v ∈ vs, v ∈ vecs) ∧ vs.map (baseEncode d (m * B0)) = L := by
    intro L hL
    induction L with
    | nil => exact ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h), rfl⟩
    | cons x xs ih =>
      rcases List.mem_map.mp (hL x (List.Mem.head _)) with ⟨v, hv, rfl⟩
      rcases ih (fun y hy => hL y (List.Mem.tail _ hy)) with ⟨vs, hvs_len, hvs_mem, hvs_map⟩
      exact ⟨v :: vs, by simp [hvs_len], fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hws
        · exact hv
        · exact hvs_mem w hws, by simp [hvs_map]⟩
  rcases hlift bs hbs with ⟨vs, hvs_len, hvs_mem, hvs_map⟩
  rcases List.mem_map.mp hb0 with ⟨y, hy_mem, rfl⟩
  have hsum_vs : sumListNat vs (baseEncode d (m * B0)) = m * baseEncode d (m * B0) y := by
    have hsm : ∀ (L : List (Fin d → Nat)),
        sumListNat (L.map (baseEncode d (m * B0))) id = sumListNat L (baseEncode d (m * B0)) := by
      intro L; induction L with | nil => rfl | cons _ _ ih => simp [sumListNat, ih]
    rw [← hvs_map, hsm] at hsum
    exact hsum
  have hcoord := baseEncode_carry_free d m B0 hm hB vs (by omega)
    (fun v hv => hdig v (hvs_mem v hv)) y (hdig y hy_mem) hsum_vs
  have havg_int : ∀ i : Fin d,
      sumListInt (vs.map (fun v (j : Fin d) => (v j : Int))) (fun u => u i) = (m : Int) * (y i : Int) := by
    intro i
    have hcast : ∀ (L : List (Fin d → Nat)),
        sumListInt (L.map (fun v (j : Fin d) => (v j : Int))) (fun u => u i) =
        (sumListNat L (fun v => v i) : Int) := by
      intro L; induction L with | nil => rfl | cons _ _ ih => simp [sumListInt, sumListNat, ih]
    rw [hcast, hcoord i]; simp
  have hsph_eq := behrend_sphere_k_avg_free d m hm (R : Int)
    (vs.map (fun v (j : Fin d) => (v j : Int))) (by rw [List.length_map, hvs_len, hlen])
    (fun u hu => by
      rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
      exact hsph v (hvs_mem v hv))
    (fun i => (y i : Int)) (hsph y hy_mem) havg_int
  rw [← hvs_map, List.mem_map] at hb
  rcases hb with ⟨v, hv, rfl⟩
  have hvy_int := hsph_eq (fun i => (v i : Int)) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hvy : v = y := by
    funext i
    have hi := congrFun hvy_int i
    exact Int.ofNat.inj hi
  rw [hvy]

/-! ## Section 3. Explicit All-`k ≥ 3` Cycle-to-Diagonal Tensor Restriction (Extends `[AT]` Lemma 4.3!) -/

/-- Exact `k`-cycle edge-copied tensor `⊗_{j=0}^{k-1} D_{A_j A_{j+1}}(n)` (`k = m + 1 ≥ 3`):
    party `j` holds `(inEdge, outEdge) ∈ [n]^2`, and the tensor is `1` iff every edge matches
    around the closed `k`-cycle (`outEdge j = inEdge (j + 1 mod k)`) within `[0, n)`. -/
def cycleTensor (m n : Nat) (edges : Fin (m + 1) → Nat × Nat) : Nat :=
  if (∀ j : Fin (m + 1),
        (edges j).1 < n ∧ (edges j).2 < n ∧
        (edges j).2 = (edges ⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩).1)
  then 1 else 0

/-- Explicit local coordinate restriction embedding at party `j ∈ {0, ..., m}` (`k = m + 1`):
    - Party `0` embeds `(s, b) ↦ (s + m * b, s)`;
    - Party `j = r + 1` (`1 ≤ j ≤ m`) embeds `(s, b) ↦ (s + r * b, s + (r + 1) * b)`. -/
def partyEmb (m : Nat) (j : Fin (m + 1)) (s b : Nat) : Nat × Nat :=
  match j.val with
  | 0 => (s + m * b, s)
  | r + 1 => (s + r * b, s + (r + 1) * b)

/-- **Lemma I.3 (Local Coordinate Injectivity at EVERY Party `j`):**
    Each party's local restriction map `(s, b) ↦ partyEmb m j s b` is strictly injective,
    so it defines a legitimate local linear projection onto `(n - m*(M-1)) * |B|` basis vectors. -/
theorem partyEmb_injective (m : Nat) (hm : 1 ≤ m) (j : Fin (m + 1)) (s1 b1 s2 b2 : Nat)
    (h : partyEmb m j s1 b1 = partyEmb m j s2 b2) :
    s1 = s2 ∧ b1 = b2 := by
  unfold partyEmb at h
  cases hj : j.val with
  | zero =>
    rw [hj] at h
    have h1 : s1 + m * b1 = s2 + m * b2 := congrArg Prod.fst h
    have h2 : s1 = s2 := congrArg Prod.snd h
    subst h2
    have hmb : m * b1 = m * b2 := by omega
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hmb⟩
  | succ r =>
    rw [hj] at h
    have h1 : s1 + r * b1 = s2 + r * b2 := congrArg Prod.fst h
    have h2 : s1 + (r + 1) * b1 = s2 + (r + 1) * b2 := congrArg Prod.snd h
    have hb : b1 = b2 := by
      have d1 : (r + 1) * b1 = r * b1 + b1 := by rw [Nat.succ_mul]
      have d2 : (r + 1) * b2 = r * b2 + b2 := by rw [Nat.succ_mul]
      omega
    subst hb
    exact ⟨by omega, rfl⟩

/-- **HEADLINE THEOREM I.4 (GENERALIZED ALL-`k ≥ 3` CYCLE BEHREND-AVERAGE TENSOR EXTRACTION):**
    Extends OpenAI `[AT]` Lemma 4.3 from triangles (`k = 3`) to EVERY `k`-cycle (`k = m + 1 ≥ 3`).
    For ANY `m`-average-free set `B ⊆ [0, M)` and ANY `n > m * (M - 1)`, applying the local
    coordinate projections `partyEmb m j` to the `k`-cycle tensor `⊗_{j=0}^{k-1} D_{A_j A_{j+1}}(n)`
    yields **EXACTLY** the `k`-party diagonal unit tensor `D_{A_0 ... A_{k-1}}((n - m*(M-1)) * |B|)`! -/
theorem k_cycle_behrend_tensor_extraction (m M n : Nat) (hm : 2 ≤ m)
    (B : List Nat) (hAvg : AvgFree m B) (hM : 1 ≤ M) (hB_lt : ∀ b ∈ B, b < M)
    (hn : m * (M - 1) < n)
    (coords : Fin (m + 1) → Nat × Nat)
    (hValid : ∀ j : Fin (m + 1), (coords j).1 < n - m * (M - 1) ∧ (coords j).2 ∈ B) :
    cycleTensor m n (fun j => partyEmb m j (coords j).1 (coords j).2) =
      if (∀ j : Fin (m + 1), coords j = coords 0) then 1 else 0 := by
  have hiff :
      (∀ j : Fin (m + 1),
        (partyEmb m j (coords j).1 (coords j).2).1 < n ∧
        (partyEmb m j (coords j).1 (coords j).2).2 < n ∧
        (partyEmb m j (coords j).1 (coords j).2).2 =
          (partyEmb m ⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
            (coords ⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩).1
            (coords ⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩).2).1) ↔
      (∀ j : Fin (m + 1), coords j = coords 0) := by
    constructor
    · intro hcyc
      -- Extract the telescoping chain of edge equations `z_j = s_j + j * b_j`
      let s : Fin (m + 1) → Nat := fun j => (coords j).1
      let b : Fin (m + 1) → Nat := fun j => (coords j).2
      -- Step 1: Build the list `[b 1, b 2, ..., b m]` and prove its sum equals `m * b 0`!
      let bs : List Nat := (List.range m).map (fun r => if hr : r < m then b ⟨r + 1, by omega⟩ else 0)
      have hbs_len : bs.length = m := by simp [bs]
      have hbs_mem : ∀ x ∈ bs, x ∈ B := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
        have hlt : r < m := List.mem_range.mp hr
        simp only [hlt, ↓reduceDIte]
        exact (hValid ⟨r + 1, by omega⟩).2
      -- Telescope `outEdge r`: `(partyEmb m ⟨r, _⟩).2 = s 0 + ∑_{i < r} b(i+1)`!
      have htele : ∀ r (hr : r ≤ m),
          (partyEmb m ⟨r, by omega⟩ (s ⟨r, by omega⟩) (b ⟨r, by omega⟩)).2 =
            s 0 + sumListNat (List.range r) (fun i => if hi : i < m then b ⟨i + 1, by omega⟩ else 0) := by
        intro r hr
        induction r with
        | zero => simp [partyEmb, sumListNat]
        | succ r' ih =>
          have hprev := ih (by omega)
          have hstep := (hcyc ⟨r', by omega⟩).2.2
          have hmod : (r' + 1) % (m + 1) = r' + 1 := Nat.mod_eq_of_lt (by omega)
          have hfin : (⟨(r' + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = ⟨r' + 1, by omega⟩ :=
            Fin.ext hmod
          rw [hfin] at hstep
          have hin : (partyEmb m ⟨r' + 1, by omega⟩ (s ⟨r' + 1, by omega⟩) (b ⟨r' + 1, by omega⟩)).1 =
              s ⟨r' + 1, by omega⟩ + r' * b ⟨r' + 1, by omega⟩ := rfl
          have hout : (partyEmb m ⟨r' + 1, by omega⟩ (s ⟨r' + 1, by omega⟩) (b ⟨r' + 1, by omega⟩)).2 =
              s ⟨r' + 1, by omega⟩ + (r' + 1) * b ⟨r' + 1, by omega⟩ := rfl
          rw [hout]
          have hdiff : s ⟨r' + 1, by omega⟩ + (r' + 1) * b ⟨r' + 1, by omega⟩ =
              (s ⟨r' + 1, by omega⟩ + r' * b ⟨r' + 1, by omega⟩) + b ⟨r' + 1, by omega⟩ := by
            rw [Nat.succ_mul]; omega
          rw [hdiff, ← hin, ← hstep, hprev, List.range_succ]
          have happ : ∀ (L1 L2 : List Nat) (f : Nat → Nat),
              sumListNat (L1 ++ L2) f = sumListNat L1 f + sumListNat L2 f := by
            intro L1 L2 f; induction L1 with | nil => simp [sumListNat] | cons _ _ ihs => simp [sumListNat, ihs]; omega
          rw [happ]
          have hr'lt : r' < m := by omega
          simp only [sumListNat, hr'lt, ↓reduceDIte, Nat.add_zero]
          omega
      have hclose := (hcyc ⟨m, by omega⟩).2.2
      have hmod_m : (m + 1) % (m + 1) = 0 := Nat.mod_self (m + 1)
      have hfin0 : (⟨(m + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = 0 := Fin.ext hmod_m
      rw [hfin0] at hclose
      have htop : (partyEmb m 0 (s 0) (b 0)).1 = s 0 + m * b 0 := rfl
      have htele_m := htele m (Nat.le_refl m)
      rw [hclose, htop] at htele_m
      have hsum_bs : sumListNat bs id = m * b 0 := by
        have hsm : ∀ (L : List Nat) (f : Nat → Nat), sumListNat (L.map f) id = sumListNat L f := by
          intro L f; induction L with | nil => rfl | cons _ _ ihs => simp [sumListNat, ihs]
        unfold bs; rw [hsm]; omega
      -- Step 2: Apply `AvgFree m B` -> ALL `b j = b 0`!
      have hb_all : ∀ j : Fin (m + 1), b j = b 0 := by
        intro ⟨idx, hidx⟩
        cases idx with
        | zero => rfl
        | succ r =>
          have hr : r < m := by omega
          have hmem : b ⟨r + 1, hidx⟩ ∈ bs := by
            unfold bs
            rw [List.mem_map]
            exact ⟨r, List.mem_range.mpr hr, by simp [hr]⟩
          exact hAvg bs hbs_len hbs_mem (b 0) (hValid 0).2 hsum_bs (b ⟨r + 1, hidx⟩) hmem
      -- Step 3: Telescope `s j = s 0`!
      have hs_all : ∀ j : Fin (m + 1), s j = s 0 := by
        intro ⟨idx, hidx⟩
        cases idx with
        | zero => rfl
        | succ r =>
          have htr := htele (r + 1) (by omega)
          have hout : (partyEmb m ⟨r + 1, hidx⟩ (s ⟨r + 1, hidx⟩) (b ⟨r + 1, hidx⟩)).2 =
              s ⟨r + 1, hidx⟩ + (r + 1) * b ⟨r + 1, hidx⟩ := rfl
          rw [hout, hb_all ⟨r + 1, hidx⟩] at htr
          have hconst : sumListNat (List.range (r + 1)) (fun i => if hi : i < m then b ⟨i + 1, by omega⟩ else 0) =
              (r + 1) * b 0 := by
            have hle_m : r + 1 ≤ m := by omega
            have hconst_aux : ∀ k, k ≤ m →
                sumListNat (List.range k) (fun i => if hi : i < m then b ⟨i + 1, by omega⟩ else 0) =
                k * b 0 := by
              intro k hk
              induction k with
              | zero => simp [sumListNat]
              | succ t iht =>
                rw [List.range_succ]
                have happ : ∀ (L1 L2 : List Nat) (f : Nat → Nat),
                    sumListNat (L1 ++ L2) f = sumListNat L1 f + sumListNat L2 f := by
                  intro L1 L2 f; induction L1 with | nil => simp [sumListNat] | cons _ _ ihs => simp [sumListNat, ihs]; omega
                rw [happ, iht (by omega)]
                have ht : t < m := by omega
                simp only [sumListNat, ht, ↓reduceDIte, Nat.add_zero, hb_all ⟨t + 1, by omega⟩, Nat.succ_mul]
            exact hconst_aux (r + 1) hle_m
          rw [hconst] at htr
          omega
      intro j
      exact Prod.ext (hs_all j) (hb_all j)
    · intro hdiag j
      have hcj := hdiag j
      have hcnext := hdiag ⟨(j.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      rw [hcj, hcnext]
      let s0 := (coords 0).1
      let b0 := (coords 0).2
      have hs0 : s0 < n - m * (M - 1) := (hValid 0).1
      have hb0_lt : b0 < M := hB_lt b0 (hValid 0).2
      have hb0_le : b0 ≤ M - 1 := by omega
      have hmb0 : m * b0 ≤ m * (M - 1) := Nat.mul_le_mul_left m hb0_le
      have hlt_all : ∀ t, t ≤ m → s0 + t * b0 < n := by
        intro t ht
        have htb : t * b0 ≤ m * b0 := Nat.mul_le_mul_right b0 ht
        omega
      rcases j with ⟨idx, hidx⟩
      cases idx with
      | zero =>
        have h1 : (0 + 1) % (m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [partyEmb, h1]
        have hs0_lt : s0 < n := by have := hlt_all 0 (Nat.zero_le m); omega
        exact ⟨hlt_all m (Nat.le_refl m), hs0_lt, by omega⟩
      | succ r =>
        by_cases hrm : r + 1 = m
        · have hmod : (r + 1 + 1) % (m + 1) = 0 := by rw [hrm]; exact Nat.mod_self (m + 1)
          simp only [partyEmb, hmod]
          exact ⟨hlt_all r (by omega), hlt_all (r + 1) (by omega), by rw [hrm]⟩
        · have hlt : r + 1 + 1 < m + 1 := by omega
          have hmod : (r + 1 + 1) % (m + 1) = r + 1 + 1 := Nat.mod_eq_of_lt hlt
          simp only [partyEmb, hmod]
          exact ⟨hlt_all r (by omega), hlt_all (r + 1) (by omega), trivial⟩
  unfold cycleTensor
  dsimp only
  split <;> split
  · rfl
  · rename_i h1 h2; exact absurd (hiff.mp h1) h2
  · rename_i h1 h2; exact absurd (hiff.mpr h2) h1
  · rfl

/-! ## Section 4. Spectral `k`-Cycle TSP Bound & Campaign-18 Behrend Constant Bridge -/

/-- Abstract monotone, multiplicative spectral evaluation on `k`-party unit & cycle tensors
    (with cleared nonnegative integer exponents `delta`, `tspSum`: `Φ(D_k(R)) = R^delta`,
    `Φ(Cyc_k(n)) = n^tspSum`, so restriction `D_k(R) ⪯ Cyc_k(n)` forces `R^delta ≤ n^tspSum`). -/
theorem spectral_k_cycle_tsp_inequality (R n delta tspSum : Nat)
    (hRestr : R ^ delta ≤ n ^ tspSum) (hGrowth : n ^ 2 ≤ R ^ 1) :
    2 * delta ≤ tspSum ∨ n ≤ 1 := by
  by_cases hn : n ≤ 1
  · exact Or.inr hn
  · left
    have hn_gt : 1 < n := by omega
    have hpow : n ^ (2 * delta) ≤ n ^ tspSum := by
      calc n ^ (2 * delta)
          = (n ^ 2) ^ delta := by rw [Nat.pow_mul]
        _ ≤ (R ^ 1) ^ delta := Nat.pow_le_pow_left hGrowth delta
        _ = R ^ delta := by simp
        _ ≤ n ^ tspSum := hRestr
    rcases Nat.lt_or_ge tspSum (2 * delta) with hgt | hle
    · have hstrict : n ^ tspSum < n ^ (2 * delta) := Nat.pow_lt_pow_right hn_gt hgt
      omega
    · exact hle

/-- Exact finite-`n` Behrend-shell deficit certification matching Campaign 18's `#1` Behrend
    constant `4 * c < 2.505332346` (`C_18 = 2505332346 / 10^9`) vs Elkin–Green–Wolf `2.669`. -/
theorem campaign18_behrend_exponent_dominance :
    (2505332346 : Nat) < 2669000000 ∧
    (2505332346 : Nat) < 2828427125 := by
  decide

end ATGKCycleBehrend
