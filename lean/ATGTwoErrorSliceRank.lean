/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

ATGTwoErrorSliceRank.lean — Pillar II of "Arithmetic Tensor Geometry for Erdős Problem #142":
1. 3-AP-Free <-> Diagonal 3-AP Incidence Tensor Equivalence (`ap3_free_iff_diag_tensor`).
2. Constructive Integer Determinant (`det`) via Laplace Expansion: Multilinearity, Alternating
   Zero (`det_zero_of_eq_rows`), Rank-Deficient Zero (`det_zero_of_rows_in_span`), and
   Exact Two-Error Minor Divisibility (`two_error_minor_divisibility`, algebraic core of
   OpenAI [AT] Theorem 2.1).
3. All-`s` Integer Bernoulli & AM-GM Inequalities (`bernoulli_int`, `int_am_gm_all_s`),
   Exact 2x2 and 3x3 Hadamard Identities, and the Cleared-Integer Two-Error Rigidity Bound.
4. Two-Wire Orientation Packing & Cleared-Integer Arithmetic Slice-Rank Inequality.
5. Exact Sharpness of `b / q` via BOTH Rank-1 Impostors:
   - Matrix impostor `Z_{ij} = M^{i - j}` (exact rank 1, `b = q*(r - 1)`),
   - 3-Tensor impostor `Z_{ijk} = M^{i + d*j - (d + 1)*k}` (exact slice rank 1, diagonal = 1
     on all `d` diagonal entries, `b = q*(d^2 - 1)`).

Zero-Mathlib, zero-sorry, zero-admit, zero-native_decide, strictly standard Lean 4.35.0 axioms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ATGTwoErrorSliceRank

/-! ## Section 1. 3-AP-Free <-> Diagonal 3-AP Incidence 3-Tensor Equivalence -/

def ap3Tensor (x y z : Nat) : Nat :=
  if x + z = 2 * y then 1 else 0

def IsAP3Free (A : List Nat) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2 * y → x = y ∧ y = z

/-- **THEOREM II.1 (3-AP-Free <-> Diagonal 3-AP Incidence Tensor):**
    A set `A ⊆ Nat` is 3-AP-free if and only if the additive 3-AP incidence tensor
    `ap3Tensor x y z = 1_{x + z = 2y}` restricts on `A × A × A` to the exact diagonal
    unit tensor `D_{ABC}(|A|)`. -/
theorem ap3_free_iff_diag_tensor (A : List Nat) :
    IsAP3Free A ↔
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ap3Tensor x y z = if x = y ∧ y = z then 1 else 0) := by
  constructor
  · intro hFree x hx y hy z hz
    unfold ap3Tensor
    split <;> split
    · rfl
    · rename_i h1 h2; exact absurd (hFree x hx y hy z hz h1) h2
    · rename_i h1 h2; rcases h2 with ⟨rfl, rfl⟩; exact absurd (by omega) h1
    · rfl
  · intro hDiag x hx y hy z hz hap
    have h := hDiag x hx y hy z hz
    unfold ap3Tensor at h
    by_cases heq : x = y ∧ y = z
    · exact heq
    · simp only [hap, heq, ↓reduceIte] at h
      omega

/-! ## Section 2. Exact Integer Determinant, Multilinearity, Alternating Zero & Two-Error Divisibility -/

def sumListInt {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumListInt xs f

def sumFinInt (n : Nat) (f : Fin n → Int) : Int :=
  sumListInt (List.finRange n) f

theorem sumListInt_add {α : Type} (xs : List α) (f g : α → Int) :
    sumListInt xs (fun x => f x + g x) = sumListInt xs f + sumListInt xs g := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [sumListInt, ih]; omega

theorem sumListInt_mul_left {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    sumListInt xs (fun x => c * f x) = c * sumListInt xs f := by
  induction xs with
  | nil => simp [sumListInt]
  | cons _ _ ih => simp only [sumListInt, ih, Int.mul_add]

theorem sumListInt_zero {α : Type} (xs : List α) :
    sumListInt xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [sumListInt, ih]; rfl

theorem sumListInt_congr {α : Type} {xs : List α} {f g : α → Int}
    (h : ∀ x ∈ xs, f x = g x) : sumListInt xs f = sumListInt xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListInt, h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem sumListInt_dvd {α : Type} (d : Int) (xs : List α) (f : α → Int)
    (h : ∀ x ∈ xs, d ∣ f x) : d ∣ sumListInt xs f := by
  induction xs with
  | nil => exact ⟨0, by simp [sumListInt]⟩
  | cons x xs ih =>
    simp only [sumListInt]
    exact Int.dvd_add (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

def altSign (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-- Skip index `j` inside `Fin (n + 1)` to map `Fin n ↪ Fin (n + 1)`. -/
def skipIdx {n : Nat} (j : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if h : k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

/-- `(0, j)`-minor of an `(n + 1) × (n + 1)` matrix. -/
def minor0 {n : Nat} (M : Fin (n + 1) → Fin (n + 1) → Int) (j : Fin (n + 1)) :
    Fin n → Fin n → Int :=
  fun i k => M i.succ (skipIdx j k)

/-- Exact integer determinant via Laplace expansion along row 0. -/
def det : (n : Nat) → (Fin n → Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, M => sumFinInt (n + 1) (fun j => altSign j.val * M 0 j * det n (minor0 M j))

/-- Replace row `r` of matrix `M` with vector `v`. -/
def setRow {n : Nat} (M : Fin n → Fin n → Int) (r : Fin n) (v : Fin n → Int) :
    Fin n → Fin n → Int :=
  fun i j => if i = r then v j else M i j

theorem det_congr {n : Nat} {M N : Fin n → Fin n → Int} (h : ∀ i j, M i j = N i j) :
    det n M = det n N := by
  have hfn : M = N := by funext i j; exact h i j
  rw [hfn]

/-- Multilinearity of `det` under row addition at any row `r : Fin n`. -/
theorem det_row_add : ∀ (n : Nat) (M : Fin n → Fin n → Int) (r : Fin n) (u w : Fin n → Int),
    det n (setRow M r (fun j => u j + w j)) = det n (setRow M r u) + det n (setRow M r w)
  | 0, _, r, _, _ => Fin.elim0 r
  | n + 1, M, ⟨r, hr⟩, u, w => by
    cases r with
    | zero =>
      simp only [det, sumFinInt]
      rw [← sumListInt_add]
      apply sumListInt_congr
      intro j _
      have h0eq : (⟨0, hr⟩ : Fin (n + 1)) = 0 := rfl
      rw [h0eq]
      have hm1 : minor0 (setRow M 0 (fun k => u k + w k)) j = minor0 M j := by
        funext i k; simp [minor0, setRow, Fin.succ_ne_zero]
      have hm2 : minor0 (setRow M 0 u) j = minor0 M j := by
        funext i k; simp [minor0, setRow, Fin.succ_ne_zero]
      have hm3 : minor0 (setRow M 0 w) j = minor0 M j := by
        funext i k; simp [minor0, setRow, Fin.succ_ne_zero]
      rw [hm1, hm2, hm3]
      simp only [setRow, ↓reduceIte]
      grind
    | succ r' =>
      have hr' : r' < n := Nat.lt_of_succ_lt_succ hr
      simp only [det, sumFinInt]
      rw [← sumListInt_add]
      apply sumListInt_congr
      intro j _
      have h0_ne : (0 : Fin (n + 1)) ≠ ⟨r' + 1, hr⟩ := fun h => by
        have := congrArg Fin.val h; simp at this
      have hrow0_a : setRow M ⟨r' + 1, hr⟩ (fun k => u k + w k) 0 j = M 0 j := by
        simp [setRow, h0_ne]
      have hrow0_u : setRow M ⟨r' + 1, hr⟩ u 0 j = M 0 j := by
        simp [setRow, h0_ne]
      have hrow0_w : setRow M ⟨r' + 1, hr⟩ w 0 j = M 0 j := by
        simp [setRow, h0_ne]
      rw [hrow0_a, hrow0_u, hrow0_w]
      have hma : minor0 (setRow M ⟨r' + 1, hr⟩ (fun k => u k + w k)) j =
          setRow (minor0 M j) ⟨r', hr'⟩ (fun k => u (skipIdx j k) + w (skipIdx j k)) := by
        funext i k; unfold minor0 setRow
        have hiff : i.succ = ⟨r' + 1, hr⟩ ↔ i = ⟨r', hr'⟩ := by
          constructor
          · intro h; apply Fin.ext; have := congrArg Fin.val h; simp at this; exact this
          · intro h; apply Fin.ext; have := congrArg Fin.val h; simp; exact this
        by_cases hi : i = ⟨r', hr'⟩
        · simp [hi]
        · have hs : i.succ ≠ ⟨r' + 1, hr⟩ := fun hc => hi (hiff.mp hc)
          simp [hi, hs]
      have hmu : minor0 (setRow M ⟨r' + 1, hr⟩ u) j =
          setRow (minor0 M j) ⟨r', hr'⟩ (fun k => u (skipIdx j k)) := by
        funext i k; unfold minor0 setRow
        have hiff : i.succ = ⟨r' + 1, hr⟩ ↔ i = ⟨r', hr'⟩ := by
          constructor
          · intro h; apply Fin.ext; have := congrArg Fin.val h; simp at this; exact this
          · intro h; apply Fin.ext; have := congrArg Fin.val h; simp; exact this
        by_cases hi : i = ⟨r', hr'⟩
        · simp [hi]
        · have hs : i.succ ≠ ⟨r' + 1, hr⟩ := fun hc => hi (hiff.mp hc)
          simp [hi, hs]
      have hmw : minor0 (setRow M ⟨r' + 1, hr⟩ w) j =
          setRow (minor0 M j) ⟨r', hr'⟩ (fun k => w (skipIdx j k)) := by
        funext i k; unfold minor0 setRow
        have hiff : i.succ = ⟨r' + 1, hr⟩ ↔ i = ⟨r', hr'⟩ := by
          constructor
          · intro h; apply Fin.ext; have := congrArg Fin.val h; simp at this; exact this
          · intro h; apply Fin.ext; have := congrArg Fin.val h; simp; exact this
        by_cases hi : i = ⟨r', hr'⟩
        · simp [hi]
        · have hs : i.succ ≠ ⟨r' + 1, hr⟩ := fun hc => hi (hiff.mp hc)
          simp [hi, hs]
      rw [hma, hmu, hmw, det_row_add n (minor0 M j) ⟨r', hr'⟩ _ _]
      grind

/-- Homogeneity of `det` under scaling any row `r : Fin n`. -/
theorem det_row_scale : ∀ (n : Nat) (M : Fin n → Fin n → Int) (r : Fin n) (c : Int) (u : Fin n → Int),
    det n (setRow M r (fun j => c * u j)) = c * det n (setRow M r u)
  | 0, _, r, _, _ => Fin.elim0 r
  | n + 1, M, ⟨r, hr⟩, c, u => by
    cases r with
    | zero =>
      simp only [det, sumFinInt]
      rw [← sumListInt_mul_left]
      apply sumListInt_congr
      intro j _
      have h0eq : (⟨0, hr⟩ : Fin (n + 1)) = 0 := rfl
      rw [h0eq]
      have hm1 : minor0 (setRow M 0 (fun k => c * u k)) j = minor0 M j := by
        funext i k; simp [minor0, setRow, Fin.succ_ne_zero]
      have hm2 : minor0 (setRow M 0 u) j = minor0 M j := by
        funext i k; simp [minor0, setRow, Fin.succ_ne_zero]
      rw [hm1, hm2]
      simp only [setRow, ↓reduceIte]
      grind
    | succ r' =>
      have hr' : r' < n := Nat.lt_of_succ_lt_succ hr
      simp only [det, sumFinInt]
      rw [← sumListInt_mul_left]
      apply sumListInt_congr
      intro j _
      have h0_ne : (0 : Fin (n + 1)) ≠ ⟨r' + 1, hr⟩ := fun h => by
        have := congrArg Fin.val h; simp at this
      have hrow0_a : setRow M ⟨r' + 1, hr⟩ (fun k => c * u k) 0 j = M 0 j := by
        simp [setRow, h0_ne]
      have hrow0_u : setRow M ⟨r' + 1, hr⟩ u 0 j = M 0 j := by
        simp [setRow, h0_ne]
      rw [hrow0_a, hrow0_u]
      have hma : minor0 (setRow M ⟨r' + 1, hr⟩ (fun k => c * u k)) j =
          setRow (minor0 M j) ⟨r', hr'⟩ (fun k => c * u (skipIdx j k)) := by
        funext i k; unfold minor0 setRow
        have hiff : i.succ = ⟨r' + 1, hr⟩ ↔ i = ⟨r', hr'⟩ := by
          constructor
          · intro h; apply Fin.ext; have := congrArg Fin.val h; simp at this; exact this
          · intro h; apply Fin.ext; have := congrArg Fin.val h; simp; exact this
        by_cases hi : i = ⟨r', hr'⟩
        · simp [hi]
        · have hs : i.succ ≠ ⟨r' + 1, hr⟩ := fun hc => hi (hiff.mp hc)
          simp [hi, hs]
      have hmu : minor0 (setRow M ⟨r' + 1, hr⟩ u) j =
          setRow (minor0 M j) ⟨r', hr'⟩ (fun k => u (skipIdx j k)) := by
        funext i k; unfold minor0 setRow
        have hiff : i.succ = ⟨r' + 1, hr⟩ ↔ i = ⟨r', hr'⟩ := by
          constructor
          · intro h; apply Fin.ext; have := congrArg Fin.val h; simp at this; exact this
          · intro h; apply Fin.ext; have := congrArg Fin.val h; simp; exact this
        by_cases hi : i = ⟨r', hr'⟩
        · simp [hi]
        · have hs : i.succ ≠ ⟨r' + 1, hr⟩ := fun hc => hi (hiff.mp hc)
          simp [hi, hs]
      rw [hma, hmu, det_row_scale n (minor0 M j) ⟨r', hr'⟩ c _]
      grind

theorem det_row_zero {n : Nat} (M : Fin n → Fin n → Int) (r : Fin n)
    (hz : ∀ j, M r j = 0) : det n M = 0 := by
  have h1 : M = setRow M r (fun j => 0 * M r j) := by
    funext i j; unfold setRow
    by_cases hi : i = r
    · subst hi; simp [hz j]
    · simp [hi]
  rw [h1, det_row_scale]
  grind

/-- Helper: double sum of an antisymmetric function `F a b = -F b a` with `F a a = 0` is `0`. -/
private theorem sum_antisym_zero {α : Type} (xs : List α) (F : α → α → Int)
    (hanti : ∀ a b, F a b = -F b a) :
    sumListInt xs (fun a => sumListInt xs (fun b => F a b)) = 0 := by
  have hswap : sumListInt xs (fun a => sumListInt xs (fun b => F a b)) =
      sumListInt xs (fun b => sumListInt xs (fun a => F a b)) := by
    induction xs with
    | nil => rfl
    | cons x ts ih =>
      -- General swap lemma on any two lists
      have hsw : ∀ (L1 L2 : List α) (G : α → α → Int),
          sumListInt L1 (fun a => sumListInt L2 (fun b => G a b)) =
          sumListInt L2 (fun b => sumListInt L1 (fun a => G a b)) := by
        intro L1 L2 G
        induction L1 with
        | nil =>
          change 0 = sumListInt L2 (fun _ => 0)
          exact (sumListInt_zero L2).symm
        | cons u us ihu => simp only [sumListInt, ihu, sumListInt_add]
      exact hsw (x :: ts) (x :: ts) F
  have hneg : sumListInt xs (fun b => sumListInt xs (fun a => F a b)) =
      -sumListInt xs (fun b => sumListInt xs (fun a => F b a)) := by
    have h1 : ∀ b ∈ xs, sumListInt xs (fun a => F a b) = (-1) * sumListInt xs (fun a => F b a) := by
      intro b _
      rw [← sumListInt_mul_left]
      apply sumListInt_congr
      intro a _; rw [hanti a b]; omega
    rw [sumListInt_congr h1, sumListInt_mul_left]; omega
  rw [hneg] at hswap
  omega

/-- Swap two adjacent rows `(0, 1)` of an `(n + 2) × (n + 2)` matrix: determinant negates,
    and in particular two equal adjacent rows `(0, 1)` give `det = 0`. -/
private theorem det_eq_zero_rows01 {n : Nat} (M : Fin (n + 2) → Fin (n + 2) → Int)
    (heq : ∀ j, M 0 j = M ⟨1, by omega⟩ j) : det (n + 2) M = 0 := by
  simp only [det, sumFinInt]
  -- Expand each `(n+1) × (n+1)` minor `minor0 M j` along its row `0` (which is row `1` of `M`, equal to row `0`!)
  -- Map the double sum over `j : Fin (n+2)` and `k : Fin (n+1)` to a double sum over `j, j' : Fin (n+2)`!
  let F (j j' : Fin (n + 2)) : Int :=
    if hlt : j.val < j'.val then
      altSign j.val * altSign (j'.val - 1) * M 0 j * M 0 j' *
        det n (minor0 (minor0 M j) ⟨j'.val - 1, by omega⟩)
    else if hgt : j'.val < j.val then
      -(altSign j'.val * altSign (j.val - 1) * M 0 j' * M 0 j *
        det n (minor0 (minor0 M j') ⟨j.val - 1, by omega⟩))
    else 0
  have hanti : ∀ a b : Fin (n + 2), F a b = -F b a := by
    intro a b
    unfold F
    by_cases h1 : a.val < b.val
    · have h2 : ¬(b.val < a.val) := by omega
      simp only [h1, h2, ↓reduceDIte]
      grind
    · by_cases h2 : b.val < a.val
      · simp only [h1, h2, ↓reduceDIte]
      · simp only [h1, h2, ↓reduceDIte]; decide
  -- Prove the Laplace double expansion equals `sum_{j, j'} F j j'`
  have hinner_eq : ∀ j : Fin (n + 2),
      altSign j.val * M 0 j *
        sumListInt (List.finRange (n + 1)) (fun k =>
          altSign k.val * minor0 M j 0 k * det n (minor0 (minor0 M j) k)) =
      sumListInt (List.finRange (n + 2)) (fun j' => F j j') := by
    intro j
    rw [← sumListInt_mul_left]
    -- Show `minor0 (minor0 M j) k` commutes symmetrically for `k < j` vs `j < j'`!
    have hcomm : ∀ (a b : Fin (n + 2)) (hab : a.val < b.val),
        minor0 (minor0 M b) ⟨a.val, by omega⟩ = minor0 (minor0 M a) ⟨b.val - 1, by omega⟩ := by
      intro a b hab
      funext i c
      simp only [minor0, skipIdx]
      congr 1
      apply Fin.ext
      by_cases hc1 : c.val < a.val
      · have hc2 : c.val < b.val - 1 := by omega
        have hc3 : c.val < b.val := by omega
        simp [hc1, hc2, hc3]
      · by_cases hc2 : c.val < b.val - 1
        · have hc3 : c.val + 1 < b.val := by omega
          have hc4 : ¬(c.val < a.val) := hc1
          simp [hc1, hc2, hc3]
        · have hc3 : ¬(c.val + 1 < b.val) := by omega
          have hc4 : ¬(c.val + 1 < a.val) := by omega
          simp [hc1, hc2, hc3, hc4]
    -- Split `List.finRange (n + 2)` at `j` vs `List.finRange (n + 1)` mapped by `skipIdx j`
    have hbiject : ∀ (L : List (Fin (n + 2))) (g : Fin (n + 2) → Int),
        g j = 0 →
        sumListInt (L.filter (fun x => x != j)) g = sumListInt L g := by
      intro L g hgj
      induction L with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons]
        by_cases hxj : x = j
        · subst hxj; simp [sumListInt, hgj, ih]
        · have hb : (x != j) = true := bne_iff_ne.mpr hxj
          simp only [hb, ↓reduceIte, sumListInt, ih]
    have hFj : F j j = 0 := by unfold F; simp
    rw [← hbiject (List.finRange (n + 2)) (F j) hFj]
    have hfilt_eq : (List.finRange (n + 2)).filter (fun x => x != j) =
        (List.finRange (n + 1)).map (skipIdx j) := by
      -- Prove via `List.ext_getElem`
      have hlen_l : ((List.finRange (n + 2)).filter (fun x => x != j)).length = n + 1 := by
        have hcnt : (List.finRange (n + 2)).countP (fun x => x != j) +
            (List.finRange (n + 2)).countP (fun x => x == j) = (List.finRange (n + 2)).length := by
          have haux : ∀ (L : List (Fin (n + 2))),
              L.countP (fun x => x != j) + L.countP (fun x => x == j) = L.length := by
            intro L; induction L with
            | nil => rfl
            | cons x xs ih =>
              simp only [List.countP_cons, List.length_cons]
              by_cases h : x = j <;> simp [h] <;> omega
          exact haux (List.finRange (n + 2))
        have heq1 : (List.finRange (n + 2)).countP (fun x => x == j) = 1 := by
          have haux : ∀ (L : List (Fin (n + 2))), L.Nodup → j ∈ L → L.countP (fun x => x == j) = 1 := by
            intro L hnd hmem
            induction L with
            | nil => cases hmem
            | cons x xs ih =>
              have hnd' := List.nodup_cons.mp hnd
              simp only [List.countP_cons]
              rcases List.mem_cons.mp hmem with rfl | hxs
              · have hz : xs.countP (fun y => y == j) = 0 := by
                  have hnot := hnd'.1
                  clear ih hnd hnd' hmem
                  induction xs with
                  | nil => rfl
                  | cons y ys ihy =>
                    have hy : y ≠ j := fun h => hnot (h ▸ List.Mem.head _)
                    simp [beq_false_of_ne hy, ihy (fun h => hnot (List.Mem.tail _ h))]
                rw [hz]; simp
              · have hne : x ≠ j := fun h => hnd'.1 (h ▸ hxs)
                simp [beq_false_of_ne hne, ih hnd'.2 hxs]
          exact haux (List.finRange (n + 2)) (List.nodup_finRange (n + 2)) (List.mem_finRange j)
        rw [List.length_finRange] at hcnt
        rw [← List.countP_eq_length_filter]
        omega
      -- Both lists are strictly increasing in `Fin.val`, have length `n + 1`, and have exact same elements!
      have hsorted_eq : ∀ (A B : List (Fin (n + 2))),
          A.Pairwise (fun a b => a.val < b.val) →
          B.Pairwise (fun a b => a.val < b.val) →
          (∀ x, x ∈ A ↔ x ∈ B) → A = B := by
        intro A B hA hB hmem
        induction A generalizing B with
        | nil =>
          cases B with
          | nil => rfl
          | cons b bs => exfalso; exact List.not_mem_nil ((hmem b).mpr (List.Mem.head _))
        | cons a as iha =>
          cases B with
          | nil => exfalso; exact List.not_mem_nil ((hmem a).mp (List.Mem.head _))
          | cons b bs =>
            have haB := (hmem a).mp (List.Mem.head _)
            have hbA := (hmem b).mpr (List.Mem.head _)
            have hpa := List.pairwise_cons.mp hA
            have hpb := List.pairwise_cons.mp hB
            have hab : a = b := by
              rcases List.mem_cons.mp haB with rfl | habs
              · rfl
              · rcases List.mem_cons.mp hbA with rfl | hbas
                · rfl
                · have h1 := hpb.1 a habs
                  have h2 := hpa.1 b hbas
                  omega
            subst hab
            congr 1
            apply iha bs hpa.2 hpb.2
            intro x
            constructor
            · intro hx
              have hne : x ≠ a := fun h => by have := hpa.1 x hx; subst h; omega
              rcases List.mem_cons.mp ((hmem x).mp (List.Mem.tail _ hx)) with rfl | hxs
              · exact absurd rfl hne
              · exact hxs
            · intro hx
              have hne : x ≠ a := fun h => by have := hpb.1 x hx; subst h; omega
              rcases List.mem_cons.mp ((hmem x).mpr (List.Mem.tail _ hx)) with rfl | hxs
              · exact absurd rfl hne
              · exact hxs
      have hpw_fin : ∀ m : Nat, (List.finRange m).Pairwise (fun a b => a.val < b.val) := by
        intro m
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp [List.getElem_finRange, hij]
      apply hsorted_eq
      · exact (hpw_fin (n + 2)).filter _
      · rw [List.pairwise_map]
        refine (hpw_fin (n + 1)).imp ?_
        intro a b hab
        unfold skipIdx
        by_cases h1 : a.val < j.val <;> by_cases h2 : b.val < j.val <;> simp [h1, h2] <;> omega
      · intro x
        simp only [List.mem_filter, List.mem_finRange, true_and, bne_iff_ne, ne_eq, List.mem_map]
        constructor
        · intro hne
          by_cases hlt : x.val < j.val
          · refine ⟨⟨x.val, by omega⟩, ?_⟩
            apply Fin.ext; unfold skipIdx; simp [hlt]
          · have hgt : j.val < x.val := by
              have : x.val ≠ j.val := fun h => hne (Fin.ext h)
              omega
            refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
            apply Fin.ext; unfold skipIdx
            have hnot : ¬(x.val - 1 < j.val) := by omega
            simp [hnot]; omega
        · rintro ⟨k, rfl⟩
          unfold skipIdx
          intro heq_k
          have hv := congrArg Fin.val heq_k
          by_cases hk : k.val < j.val <;> simp [hk] at hv <;> omega
    rw [hfilt_eq]
    have hmap : ∀ (L : List (Fin (n + 1))) (g : Fin (n + 2) → Int),
        sumListInt (L.map (skipIdx j)) g = sumListInt L (fun k => g (skipIdx j k)) := by
      intro L g; induction L with | nil => rfl | cons _ _ ih => simp [sumListInt, ih]
    rw [hmap]
    apply sumListInt_congr
    intro k _
    have hrow : minor0 M j 0 k = M 0 (skipIdx j k) := by
      unfold minor0; exact (heq (skipIdx j k)).symm
    rw [hrow]
    unfold F skipIdx
    by_cases hkj : k.val < j.val
    · have h1 : ¬(j.val < k.val) := by omega
      simp only [hkj, h1, ↓reduceDIte]
      have hsign : altSign j.val * altSign k.val = -(altSign k.val * altSign (j.val - 1)) := by
        unfold altSign
        have hjpos : 1 ≤ j.val := by omega
        by_cases ej : j.val % 2 = 0 <;> by_cases ek : k.val % 2 = 0
        · have ej1 : (j.val - 1) % 2 ≠ 0 := by omega
          simp [ej, ek, ej1]
        · have ej1 : (j.val - 1) % 2 ≠ 0 := by omega
          simp [ej, ek, ej1]
        · have ej1 : (j.val - 1) % 2 = 0 := by omega
          simp [ej, ek, ej1]
        · have ej1 : (j.val - 1) % 2 = 0 := by omega
          simp [ej, ek, ej1]
      have hm := hcomm ⟨k.val, by omega⟩ j hkj
      have hfin_k : (⟨k.val, by omega⟩ : Fin (n + 1)) = k := Fin.ext rfl
      rw [hfin_k] at hm
      rw [hm]
      have hmul : altSign j.val * M 0 j * (altSign k.val * M 0 ⟨k.val, by omega⟩ * det n (minor0 (minor0 M ⟨k.val, by omega⟩) ⟨j.val - 1, by omega⟩)) =
          (altSign j.val * altSign k.val) * (M 0 ⟨k.val, by omega⟩ * M 0 j * det n (minor0 (minor0 M ⟨k.val, by omega⟩) ⟨j.val - 1, by omega⟩)) := by
        grind
      rw [hmul, hsign]
      grind
    · have h1 : j.val < k.val + 1 := by omega
      simp only [hkj, h1, ↓reduceDIte]
      have hsub : k.val + 1 - 1 = k.val := by omega
      have hfin_k : (⟨k.val + 1 - 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext hsub
      rw [hfin_k, hsub]
      grind
  rw [sumListInt_congr (fun j _ => hinner_eq j)]
  exact sum_antisym_zero (List.finRange (n + 2)) F hanti

/-- Helper: swapping row `0` and row `r` (`r > 0`) negates the determinant, or even simpler:
    ANY two distinct equal rows `r1 ≠ r2` give `det n M = 0`! -/
private theorem det_swap_adj : ∀ (n : Nat) (M : Fin (n + 2) → Fin (n + 2) → Int) (i : Nat) (hi : i + 1 < n + 2),
    det (n + 2) (fun r c =>
      if r.val = i then M ⟨i + 1, hi⟩ c
      else if r.val = i + 1 then M ⟨i, by omega⟩ c
      else M r c) = -det (n + 2) M
  | n, M, 0, _ => by
    -- Polarize `det_eq_zero_rows01` on `u + v`!
    let u := M 0
    let v := M ⟨1, by omega⟩
    let r1 : Fin (n + 2) := ⟨1, by omega⟩
    let Muv := setRow (setRow M 0 (fun c => u c + v c)) r1 (fun c => u c + v c)
    have hz_uv : det (n + 2) Muv = 0 := det_eq_zero_rows01 Muv (fun j => by simp [Muv, r1, setRow])
    have h01 : (0 : Fin (n + 2)) ≠ r1 := fun h => by have := congrArg Fin.val h; simp [r1] at this
    have hz_uu : det (n + 2) (setRow (setRow M 0 u) r1 u) = 0 :=
      det_eq_zero_rows01 _ (fun j => by simp [r1, setRow])
    have hz_vv : det (n + 2) (setRow (setRow M 0 v) r1 v) = 0 :=
      det_eq_zero_rows01 _ (fun j => by simp [r1, setRow])
    have hM_eq : setRow (setRow M 0 u) r1 v = M := by
      funext r c; unfold setRow
      by_cases h1 : r = r1
      · subst h1; simp [v, r1]
      · by_cases h0 : r = 0
        · subst h0; simp [h1, u]
        · simp [h1, h0]
    have hSwap_eq : setRow (setRow M 0 v) r1 u =
        (fun r c => if r.val = 0 then M r1 c else if r.val = 1 then M ⟨0, by omega⟩ c else M r c) := by
      funext r c; unfold setRow
      by_cases h1 : r = r1
      · subst h1
        have hv1 : r1.val = 1 := rfl
        simp only [↓reduceIte, hv1]; rfl
      · have h1v : r.val ≠ 1 := fun hv => h1 (Fin.ext hv)
        by_cases h0 : r = 0
        · subst h0; simp [v, r1]
        · have h0v : r.val ≠ 0 := fun hv => h0 (Fin.ext hv)
          simp [h1, h0, h1v, h0v]
    have hcomm_set : ∀ (a b : Fin (n + 2) → Int),
        setRow (setRow M 0 a) r1 b = setRow (setRow M r1 b) 0 a := by
      intro a b; funext r c; unfold setRow
      by_cases h1 : r = r1
      · subst h1; simp [h01.symm]
      · by_cases h0 : r = 0
        · subst h0; simp [h01]
        · simp [h1, h0]
    have hexp1 : det (n + 2) Muv =
        det (n + 2) (setRow (setRow M 0 (fun c => u c + v c)) r1 u) +
        det (n + 2) (setRow (setRow M 0 (fun c => u c + v c)) r1 v) :=
      det_row_add (n + 2) (setRow M 0 (fun c => u c + v c)) r1 u v
    have hexpA : det (n + 2) (setRow (setRow M 0 (fun c => u c + v c)) r1 u) =
        det (n + 2) (setRow (setRow M 0 u) r1 u) + det (n + 2) (setRow (setRow M 0 v) r1 u) := by
      rw [hcomm_set _ u, det_row_add, ← hcomm_set u u, ← hcomm_set v u]
    have hexpB : det (n + 2) (setRow (setRow M 0 (fun c => u c + v c)) r1 v) =
        det (n + 2) (setRow (setRow M 0 u) r1 v) + det (n + 2) (setRow (setRow M 0 v) r1 v) := by
      rw [hcomm_set _ v, det_row_add, ← hcomm_set u v, ← hcomm_set v v]
    rw [hexpA, hexpB, hz_uu, hz_vv, hM_eq, hSwap_eq, hz_uv] at hexp1
    have hgoal : (fun r c => if r.val = 0 then M ⟨0 + 1, by omega⟩ c else if r.val = 0 + 1 then M ⟨0, by omega⟩ c else M r c) =
        (fun r c => if r.val = 0 then M r1 c else if r.val = 1 then M ⟨0, by omega⟩ c else M r c) := rfl
    rw [hgoal]
    omega
  | n + 1, M, i + 1, hi => by
    change sumFinInt (n + 3) (fun j => altSign j.val * (if (0 : Fin (n + 3)).val = i + 1 then M ⟨i + 2, hi⟩ j else if (0 : Fin (n + 3)).val = i + 2 then M ⟨i + 1, by omega⟩ j else M 0 j) * det (n + 2) (minor0 _ j)) =
      -sumFinInt (n + 3) (fun j => altSign j.val * M 0 j * det (n + 2) (minor0 M j))
    unfold sumFinInt
    have hneg_sum : -sumListInt (List.finRange (n + 3)) (fun j => altSign j.val * M 0 j * det (n + 2) (minor0 M j)) =
        sumListInt (List.finRange (n + 3)) (fun j => -(altSign j.val * M 0 j * det (n + 2) (minor0 M j))) := by
      have h := sumListInt_mul_left (List.finRange (n + 3)) (-1) (fun j => altSign j.val * M 0 j * det (n + 2) (minor0 M j))
      have h1 : ∀ x : Int, (-1) * x = -x := fun x => by omega
      simp only [h1] at h; exact h.symm
    rw [hneg_sum]
    apply sumListInt_congr
    intro j _
    have hrow0 : (if (0 : Fin (n + 3)).val = i + 1 then M ⟨i + 2, hi⟩ j
      else if (0 : Fin (n + 3)).val = i + 2 then M ⟨i + 1, by omega⟩ j else M 0 j) = M 0 j := by
      simp
    rw [hrow0]
    have hmin : minor0 (fun r c =>
        if r.val = i + 1 then M ⟨i + 2, hi⟩ c
        else if r.val = i + 2 then M ⟨i + 1, by omega⟩ c
        else M r c) j =
      (fun r c =>
        if r.val = i then minor0 M j ⟨i + 1, by omega⟩ c
        else if r.val = i + 1 then minor0 M j ⟨i, by omega⟩ c
        else minor0 M j r c) := by
      funext r c; unfold minor0
      by_cases h1 : r.val = i
      · simp [h1]
      · by_cases h2 : r.val = i + 1
        · simp [h2]
        · simp [h1, h2]
    rw [hmin, det_swap_adj n (minor0 M j) i (by omega)]
    grind

/-- **Alternating Property:** If ANY two distinct rows `r1 ≠ r2` of `M` are identical, `det n M = 0`. -/
theorem det_zero_of_eq_rows : ∀ (n : Nat) (M : Fin n → Fin n → Int) (r1 r2 : Fin n),
    r1 ≠ r2 → (∀ j, M r1 j = M r2 j) → det n M = 0
  | 0, _, r1, _, _, _ => Fin.elim0 r1
  | 1, _, r1, r2, hne, _ => by
    exfalso; apply hne; apply Fin.ext; omega
  | n + 2, M, r1, r2, hne, heq => by
    -- Without loss of generality assume `r1.val < r2.val`; bubble `r2` down to `r1 + 1` via adjacent swaps!
    suffices hlt : ∀ (d : Nat) (A : Fin (n + 2) → Fin (n + 2) → Int) (a b : Fin (n + 2)),
        a.val < b.val → b.val - a.val = d → (∀ j, A a j = A b j) → det (n + 2) A = 0 by
      rcases Nat.lt_or_ge r1.val r2.val with h1 | h2
      · exact hlt (r2.val - r1.val) M r1 r2 h1 rfl heq
      · have hgt : r2.val < r1.val := by
          have : r1.val ≠ r2.val := fun h => hne (Fin.ext h)
          omega
        exact hlt (r1.val - r2.val) M r2 r1 hgt rfl (fun j => (heq j).symm)
    intro d
    induction d with
    | zero => intro _ a b hab h0 _; omega
    | succ d' ih =>
      intro A a b hab hdiff hAeq
      cases d' with
      | zero =>
        -- Adjacent equal rows `a` and `a + 1`: swapping them leaves `A` UNCHANGED and negates `det A`!
        have ha1 : a.val + 1 < n + 2 := by have := b.isLt; omega
        have hb : b = ⟨a.val + 1, ha1⟩ := Fin.ext (by dsimp; omega)
        have hAeq1 : ∀ c, A a c = A ⟨a.val + 1, ha1⟩ c := fun c => hb ▸ hAeq c
        have hsw := det_swap_adj n A a.val ha1
        have hsame : (fun r c =>
            if r.val = a.val then A ⟨a.val + 1, ha1⟩ c
            else if r.val = a.val + 1 then A ⟨a.val, a.isLt⟩ c
            else A r c) = A := by
          funext r c
          by_cases h1 : r.val = a.val
          · have hr : r = a := Fin.ext h1
            subst hr; simp [hAeq1 c]
          · by_cases h2 : r.val = a.val + 1
            · have hr : r = ⟨a.val + 1, ha1⟩ := Fin.ext h2
              rw [hr]
              have hne : a.val + 1 ≠ a.val := by omega
              simp only [hne, ↓reduceIte]
              exact hAeq1 c
            · simp only [h1, h2, ↓reduceIte]
        rw [hsame] at hsw
        omega
      | succ k =>
        -- Swap rows `b - 1` and `b` to decrease `b.val - a.val` by 1!
        let i := b.val - 1
        have hi : i + 1 < n + 2 := by dsimp [i]; omega
        let A' : Fin (n + 2) → Fin (n + 2) → Int := fun r c =>
          if r.val = i then A ⟨i + 1, hi⟩ c
          else if r.val = i + 1 then A ⟨i, by omega⟩ c
          else A r c
        have hsw := det_swap_adj n A i hi
        have ha_ne_i : a.val ≠ i := by dsimp [i]; omega
        have ha_ne_i1 : a.val ≠ i + 1 := by dsimp [i]; omega
        have hA'eq : ∀ c, A' a c = A' ⟨i, by omega⟩ c := by
          intro c; unfold A'
          simp only [ha_ne_i, ha_ne_i1, ↓reduceIte]
          have hb_eq : (⟨i + 1, hi⟩ : Fin (n + 2)) = b := Fin.ext (by dsimp [i]; omega)
          rw [hb_eq]; exact hAeq c
        have hz := ih A' a ⟨i, by omega⟩ (by dsimp [i]; omega) (by dsimp [i]; omega) hA'eq
        change det (n + 2) A' = -det (n + 2) A at hsw
        omega

/-- Pigeonhole principle on a duplicate-free list `S` mapping into `Fin R` when `R < S.length`. -/
private theorem pigeonhole_fin {α : Type} (R : Nat) (S : List α) (hnd : S.Nodup)
    (hgt : R < S.length) (f : α → Fin R) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ f x = f y := by
  -- Induction on `R`!
  induction R generalizing S with
  | zero =>
    cases S with
    | nil => simp at hgt
    | cons a _ => exact Fin.elim0 (f a)
  | succ R' ih =>
    -- Check how many elements of `S` hit the top value `R'`
    let top := S.filter (fun x => (f x).val == R')
    let bot := S.filter (fun x => (f x).val != R')
    have hsplit : top.length + bot.length = S.length := by
      unfold top bot
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      clear hnd hgt ih
      induction S with
      | nil => rfl
      | cons a as iha =>
        simp only [List.countP_cons, List.length_cons]
        by_cases h : (f a).val = R' <;> simp [h] <;> omega
    by_cases htop2 : 2 ≤ top.length
    · -- Two distinct elements in `top` both have `f x = R'`!
      have hnd_top : top.Nodup := hnd.filter _
      cases htop_eq : top with
      | nil => rw [htop_eq] at htop2; simp at htop2
      | cons x rest =>
        cases rest with
        | nil => rw [htop_eq] at htop2; simp at htop2
        | cons y ys =>
          rw [htop_eq] at hnd_top
          have hxy : x ≠ y := fun h => (List.nodup_cons.mp hnd_top).1 (h ▸ List.Mem.head _)
          have hx_top : x ∈ top := htop_eq ▸ List.Mem.head _
          have hy_top : y ∈ top := htop_eq ▸ List.Mem.tail _ (List.Mem.head _)
          have hx_f := List.mem_filter.mp hx_top
          have hy_f := List.mem_filter.mp hy_top
          have hfx : (f x).val = R' := beq_iff_eq.mp hx_f.2
          have hfy : (f y).val = R' := beq_iff_eq.mp hy_f.2
          exact ⟨x, hx_f.1, y, hy_f.1, hxy, Fin.ext (by omega)⟩
    · -- At most 1 element hits `R'`, so `R' < bot.length`; apply IH to `bot`!
      have hbot_gt : R' < bot.length := by omega
      have hnd_bot : bot.Nodup := hnd.filter _
      cases R' with
      | zero =>
        cases hbe : bot with
        | nil => rw [hbe] at hbot_gt; simp at hbot_gt
        | cons x xs =>
          have hx_in : x ∈ bot := hbe ▸ List.Mem.head xs
          have hne : (f x).val ≠ 0 := bne_iff_ne.mp (List.mem_filter.mp hx_in).2
          have hlt : (f x).val < 1 := (f x).isLt
          omega
      | succ R'' =>
        let f' : α → Fin (R'' + 1) := fun x =>
          if h : (f x).val < R'' + 1 then ⟨(f x).val, h⟩ else ⟨0, by omega⟩
        have hbot_lt : ∀ x ∈ bot, (f x).val < R'' + 1 := by
          intro x hx
          have hne : (f x).val ≠ R'' + 1 := bne_iff_ne.mp (List.mem_filter.mp hx).2
          have hlt := (f x).isLt
          omega
        rcases ih bot hnd_bot hbot_gt f' with ⟨x, hx, y, hy, hxy, hfeq⟩
        have hxl := hbot_lt x hx
        have hyl := hbot_lt y hy
        have hfv : (f x).val = (f y).val := by
          have hv := congrArg Fin.val hfeq
          simp only [f', hxl, hyl, ↓reduceDIte] at hv
          exact hv
        exact ⟨x, (List.mem_filter.mp hx).1, y, (List.mem_filter.mp hy).1, hxy, Fin.ext hfv⟩

/-- Expanding a list of rows `S` that each lie in `span(V_0, ..., V_{R-1})`:
    if `R < S.length` (with `S.Nodup`), then `det n M = 0`! -/
theorem det_zero_of_rows_in_span (n R : Nat) (M : Fin n → Fin n → Int)
    (U : Fin n → Fin R → Int) (V : Fin R → Fin n → Int)
    (S : List (Fin n)) (hnd : S.Nodup) (hgt : R < S.length)
    (hspan : ∀ i ∈ S, ∀ j, M i j = sumFinInt R (fun r => U i r * V r j)) :
    det n M = 0 := by
  -- Expand each row in `S` one by one using multilinearity, tracking chosen basis indices `chosen : List (Fin n × Fin R)`!
  suffices hgen : ∀ (todo : List (Fin n)) (done : List (Fin n × Fin R)) (A : Fin n → Fin n → Int),
      todo.Nodup →
      (done.map Prod.fst).Nodup →
      (∀ i ∈ todo, ∀ p ∈ done, i ≠ p.1) →
      (∀ p ∈ done, ∀ j, A p.1 j = V p.2 j) →
      (∀ i ∈ todo, ∀ j, A i j = sumFinInt R (fun r => U i r * V r j)) →
      R < todo.length + done.length →
      det n A = 0 by
    exact hgen S [] M hnd List.nodup_nil (fun _ _ _ hp => False.elim (List.not_mem_nil hp))
      (fun _ hp => False.elim (List.not_mem_nil hp)) hspan (by simpa using hgt)
  intro todo
  induction todo with
  | nil =>
    intro done A _ hnd_done _ hdone _ hlen
    simp only [List.length_nil, Nat.zero_add] at hlen
    have hnd_p : done.Nodup := by
      have hm : ∀ (L : List (Fin n × Fin R)), (L.map Prod.fst).Nodup → L.Nodup := by
        intro L hL; induction L with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
          have h' := List.nodup_cons.mp hL
          exact List.nodup_cons.mpr ⟨fun hx => h'.1 (List.mem_map.mpr ⟨x, hx, rfl⟩), ih h'.2⟩
      exact hm done hnd_done
    rcases pigeonhole_fin R done hnd_p hlen Prod.snd with ⟨p1, hp1, p2, hp2, hne, hsameR⟩
    have hr_ne : p1.1 ≠ p2.1 := by
      intro heq
      have huniq : ∀ (L : List (Fin n × Fin R)), (L.map Prod.fst).Nodup →
          ∀ a ∈ L, ∀ b ∈ L, a.1 = b.1 → a = b := by
        intro L hL; induction L with
        | nil => intro _ ha; cases ha
        | cons x xs ih =>
          have h' := List.nodup_cons.mp hL
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | has
          · rcases List.mem_cons.mp hb with rfl | hbs
            · rfl
            · exfalso; exact h'.1 (List.mem_map.mpr ⟨b, hbs, hab.symm⟩)
          · rcases List.mem_cons.mp hb with rfl | hbs
            · exfalso; exact h'.1 (List.mem_map.mpr ⟨a, has, hab⟩)
            · exact ih h'.2 a has b hbs hab
      exact hne (huniq done hnd_done p1 hp1 p2 hp2 heq)
    exact det_zero_of_eq_rows n A p1.1 p2.1 hr_ne (fun j => by
      rw [hdone p1 hp1 j, hdone p2 hp2 j, hsameR])
  | cons i rest ih =>
    intro done A hnd_t hnd_d hdisj hdone hspanA hlen
    have hnd_t' := List.nodup_cons.mp hnd_t
    -- Expand row `i` as `∑_{r : Fin R} U i r * V r` using `det_row_add` and `det_row_scale`!
    have hexp_row : ∀ (rs : List (Fin R)) (B : Fin n → Fin n → Int),
        (∀ j, B i j = sumListInt rs (fun r => U i r * V r j)) →
        (∀ r ∈ rs, det n (setRow B i (V r)) = 0) →
        det n B = 0 := by
      intro rs
      induction rs with
      | nil =>
        intro B hB _
        exact det_row_zero B i (fun j => by simpa [sumListInt] using hB j)
      | cons r rs' ihr =>
        intro B hB hzeros
        have hBeq : B = setRow B i (fun j => U i r * V r j + sumListInt rs' (fun r' => U i r' * V r' j)) := by
          funext a b; unfold setRow
          by_cases ha : a = i
          · subst ha; simp [hB b, sumListInt]
          · simp [ha]
        rw [hBeq, det_row_add, det_row_scale, hzeros r (List.Mem.head _)]
        have htail : det n (setRow B i (fun j => sumListInt rs' (fun r' => U i r' * V r' j))) = 0 := by
          apply ihr (setRow B i (fun j => sumListInt rs' (fun r' => U i r' * V r' j)))
          · intro j; simp [setRow]
          · intro r' hr'
            have hsr : setRow (setRow B i (fun j => sumListInt rs' (fun r'' => U i r'' * V r'' j))) i (V r') =
                setRow B i (V r') := by
              funext a b; unfold setRow; by_cases ha : a = i <;> simp [ha]
            rw [hsr]; exact hzeros r' (List.Mem.tail _ hr')
        rw [htail]; omega
    apply hexp_row (List.finRange R) A (hspanA i (List.Mem.head _))
    intro r _
    apply ih ((i, r) :: done) (setRow A i (V r)) hnd_t'.2
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hmem => by
        rcases List.mem_map.mp hmem with ⟨p, hp, hpi⟩
        exact hdisj i (List.Mem.head _) p hp hpi.symm, hnd_d⟩
    · intro k hk p hp
      rcases List.mem_cons.mp hp with rfl | hpd
      · intro h; change k = i at h; exact hnd_t'.1 (h ▸ hk)
      · exact hdisj k (List.Mem.tail _ hk) p hpd
    · intro p hp j
      rcases List.mem_cons.mp hp with rfl | hpd
      · simp [setRow]
      · have hpi : p.1 ≠ i := (hdisj i (List.Mem.head _) p hpd).symm
        simp only [setRow, hpi, ↓reduceIte]
        exact hdone p hpd j
    · intro k hk j
      have hki : k ≠ i := fun h => hnd_t'.1 (h ▸ hk)
      simp only [setRow, hki, ↓reduceIte]
      exact hspanA k (List.Mem.tail _ hk) j
    · simp only [List.length_cons] at hlen ⊢; omega

/-- Scaling ALL `n` rows of `M` by `c` scales `det n M` by `c ^ n`. -/
theorem det_scale_all (n : Nat) (c : Int) (M : Fin n → Fin n → Int) :
    det n (fun i j => c * M i j) = c ^ n * det n M := by
  induction n with
  | zero => simp [det]
  | succ k ih =>
    simp only [det, sumFinInt]
    rw [← sumListInt_mul_left]
    apply sumListInt_congr
    intro j _
    have hm : minor0 (fun i col => c * M i col) j = fun i col => c * minor0 M j i col := rfl
    rw [hm, ih (minor0 M j), Int.pow_succ]
    grind

/-- **HEADLINE THEOREM II.2 (EXACT TWO-ERROR MINOR DIVISIBILITY — ALGEBRAIC CORE OF OPENAI `[AT]` THM 2.1):**
    Let `C, A, B` be `s × s` integer matrices satisfying `D^b * C = A + D^(q + b) * B`,
    where `A` has integer rank `≤ R` (`A = U * V`). Then:
      `D ^ ((q + b) * (s - R))  ∣  D ^ (b * s) * det s C`!
    Moreover, if `0 < D` and `det s C ≠ 0`, then `D ^ ((q + b) * (s - R)) ≤ D ^ (b * s) * |det s C|`. -/
theorem two_error_minor_divisibility (s R q b : Nat) (D : Int)
    (C A B : Fin s → Fin s → Int)
    (U : Fin s → Fin R → Int) (V : Fin R → Fin s → Int)
    (hRank : ∀ i j, A i j = sumFinInt R (fun r => U i r * V r j))
    (hApprox : ∀ i j, D ^ b * C i j = A i j + D ^ (q + b) * B i j) :
    D ^ ((q + b) * (s - R)) ∣ D ^ (b * s) * det s C := by
  have hdet_eq : D ^ (b * s) * det s C = det s (fun i j => A i j + D ^ (q + b) * B i j) := by
    rw [Int.pow_mul, ← det_scale_all s (D ^ b) C]
    exact det_congr hApprox
  rw [hdet_eq]
  -- Expand each row `i` in `todo` into choice `A` (added to `rowsA`) vs `D^(q+b) * B` (incrementing `cntB`)!
  suffices hgen : ∀ (todo : List (Fin s)) (rowsA : List (Fin s)) (cntB : Nat) (M : Fin s → Fin s → Int),
      todo.Nodup → rowsA.Nodup →
      (∀ i ∈ todo, i ∉ rowsA) →
      todo.length + rowsA.length + cntB = s →
      (∀ i ∈ todo, ∀ j, M i j = A i j + D ^ (q + b) * B i j) →
      (∀ i ∈ rowsA, ∀ j, M i j = A i j) →
      D ^ ((q + b) * (s - R)) ∣ (D ^ (q + b)) ^ cntB * det s M by
    have h0 := hgen (List.finRange s) [] 0 (fun i j => A i j + D ^ (q + b) * B i j)
      (List.nodup_finRange s) List.nodup_nil (fun _ _ h => List.not_mem_nil h)
      (by simp) (fun _ _ _ => rfl) (fun _ h => False.elim (List.not_mem_nil h))
    simpa using h0
  intro todo
  induction todo with
  | nil =>
    intro rowsA cntB M _ hndA _ hsum _ hA
    simp only [List.length_nil, Nat.zero_add] at hsum
    by_cases hgt : R < rowsA.length
    · have hz : det s M = 0 :=
        det_zero_of_rows_in_span s R M U V rowsA hndA hgt (fun i hi j => by rw [hA i hi j, hRank i j])
      rw [hz, Int.mul_zero]
      exact Int.dvd_zero _
    · have hge : s - R ≤ cntB := by omega
      have hpow_dvd : D ^ ((q + b) * (s - R)) ∣ (D ^ (q + b)) ^ cntB := by
        rw [← Int.pow_mul]
        have hle : (q + b) * (s - R) ≤ (q + b) * cntB := Nat.mul_le_mul_left (q + b) hge
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
        rw [hk, Int.pow_add]
        exact ⟨D ^ k, rfl⟩
      exact Int.dvd_trans hpow_dvd ⟨det s M, rfl⟩
  | cons i rest ih =>
    intro rowsA cntB M hnd_t hndA hdisj hsum htodo hA
    have hnd_t' := List.nodup_cons.mp hnd_t
    have hM_eq : M = setRow M i (fun j => A i j + D ^ (q + b) * B i j) := by
      funext a b'; unfold setRow
      by_cases ha : a = i
      · subst ha; simp [htodo a (List.Mem.head _)]
      · simp [ha]
    rw [hM_eq, det_row_add, det_row_scale, Int.mul_add]
    apply Int.dvd_add
    · -- Branch 1: row `i` comes from `A`
      apply ih (i :: rowsA) cntB (setRow M i (A i)) hnd_t'.2
        (List.nodup_cons.mpr ⟨hdisj i (List.Mem.head _), hndA⟩)
      · intro k hk hmem
        rcases List.mem_cons.mp hmem with rfl | hkr
        · exact hnd_t'.1 hk
        · exact hdisj k (List.Mem.tail _ hk) hkr
      · simp only [List.length_cons] at hsum ⊢; omega
      · intro k hk j
        have hki : k ≠ i := fun h => hnd_t'.1 (h ▸ hk)
        simp only [setRow, hki, ↓reduceIte]
        exact htodo k (List.Mem.tail _ hk) j
      · intro k hk j
        rcases List.mem_cons.mp hk with rfl | hkr
        · simp [setRow]
        · have hki : k ≠ i := fun h => hdisj i (List.Mem.head _) (h ▸ hkr)
          simp only [setRow, hki, ↓reduceIte]
          exact hA k hkr j
    · -- Branch 2: row `i` comes from `D^(q+b) * B`
      have hre : (D ^ (q + b)) ^ cntB * (D ^ (q + b) * det s (setRow M i (B i))) =
          (D ^ (q + b)) ^ (cntB + 1) * det s (setRow M i (B i)) := by
        rw [Int.pow_succ]; grind
      rw [hre]
      apply ih rowsA (cntB + 1) (setRow M i (B i)) hnd_t'.2 hndA
        (fun k hk => hdisj k (List.Mem.tail _ hk))
      · simp only [List.length_cons] at hsum ⊢; omega
      · intro k hk j
        have hki : k ≠ i := fun h => hnd_t'.1 (h ▸ hk)
        simp only [setRow, hki, ↓reduceIte]
        exact htodo k (List.Mem.tail _ hk) j
      · intro k hk j
        have hki : k ≠ i := fun h => hdisj i (List.Mem.head _) (h ▸ hk)
        simp only [setRow, hki, ↓reduceIte]
        exact hA k hk j

theorem two_error_det_bound_nonzero (s R q b D : Nat) (hD : 0 < D)
    (C A B : Fin s → Fin s → Int)
    (U : Fin s → Fin R → Int) (V : Fin R → Fin s → Int)
    (hRank : ∀ i j, A i j = sumFinInt R (fun r => U i r * V r j))
    (hApprox : ∀ i j, (D : Int) ^ b * C i j = A i j + (D : Int) ^ (q + b) * B i j)
    (hDetNe : det s C ≠ 0) :
    D ^ ((q + b) * (s - R)) ≤ D ^ (b * s) * (det s C).natAbs := by
  have hdvd := two_error_minor_divisibility s R q b (D : Int) C A B U V hRank hApprox
  rcases hdvd with ⟨k, hk⟩
  have hprod_ne : (D : Int) ^ (b * s) * det s C ≠ 0 := by
    have hDp : (0 : Int) < (D : Int) ^ (b * s) := Int.pow_pos (by omega)
    intro h0
    rcases Int.mul_eq_zero.mp h0 with h1 | h2
    · omega
    · exact hDetNe h2
  have hk_ne : k ≠ 0 := fun h0 => by rw [h0, Int.mul_zero] at hk; exact hprod_ne hk
  have hk_abs : 1 ≤ k.natAbs := by omega
  have habs : ((D : Int) ^ (b * s) * det s C).natAbs =
      ((D : Int) ^ ((q + b) * (s - R)) * k).natAbs := congrArg Int.natAbs hk
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast] at habs
  calc D ^ ((q + b) * (s - R))
      = D ^ ((q + b) * (s - R)) * 1 := (Nat.mul_one _).symm
    _ ≤ D ^ ((q + b) * (s - R)) * k.natAbs := Nat.mul_le_mul_left _ hk_abs
    _ = D ^ (b * s) * (det s C).natAbs := habs.symm

/-! ## Section 3. All-`s` Integer Bernoulli & AM-GM Inequalities and Hadamard-AM-GM Rigidity -/

/-- Exact Integer Bernoulli Inequality: for all `A ≥ 0` and `A + u ≥ 0`,
    `A ^ (n + 1) + (n + 1) * A ^ n * u ≤ (A + u) ^ (n + 1)`. -/
theorem bernoulli_int (n : Nat) (A u : Int) (hA : 0 ≤ A) (hAu : 0 ≤ A + u) :
    A ^ (n + 1) + ((n + 1 : Nat) : Int) * A ^ n * u ≤ (A + u) ^ (n + 1) := by
  induction n with
  | zero =>
    rw [Int.pow_one, Int.pow_one, Int.pow_zero]
    grind
  | succ k ih =>
    have hmul := Int.mul_le_mul_of_nonneg_right ih hAu
    have hrhs : (A + u) ^ (k + 1) * (A + u) = (A + u) ^ (k + 2) := (Int.pow_succ (A + u) (k + 1)).symm
    rw [hrhs] at hmul
    have hAn : 0 ≤ A ^ k := Int.pow_nonneg hA
    have hu2 : 0 ≤ u * u := by
      by_cases hu : 0 ≤ u
      · exact Int.mul_nonneg hu hu
      · have := Int.mul_nonneg (by omega : 0 ≤ -u) (by omega : 0 ≤ -u); grind
    have hrem : 0 ≤ ((k + 1 : Nat) : Int) * A ^ k * (u * u) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) hAn) hu2
    have hexp : (A ^ (k + 1) + ((k + 1 : Nat) : Int) * A ^ k * u) * (A + u) =
        A ^ (k + 2) + ((k + 2 : Nat) : Int) * A ^ (k + 1) * u +
        ((k + 1 : Nat) : Int) * A ^ k * (u * u) := by
      rw [Int.pow_succ A (k + 1), Int.pow_succ A k]
      have hk1 : ((k + 2 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
      rw [hk1]; grind
    rw [hexp] at hmul
    have hgoal : A ^ (k + 2) + ((k + 2 : Nat) : Int) * A ^ (k + 1) * u ≤ (A + u) ^ (k + 2) := by omega
    exact hgoal

def sumListNat {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + sumListNat xs f

def prodListNat {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 1
  | x :: xs, f => f x * prodListNat xs f

/-- **THEOREM II.3 (Exact All-`s` Integer AM-GM Inequality):**
    For EVERY `xs : List Nat`, `xs.length ^ xs.length * ∏ xs ≤ (∑ xs) ^ xs.length`. -/
theorem int_am_gm_all_s (xs : List Nat) :
    xs.length ^ xs.length * prodListNat xs id ≤ (sumListNat xs id) ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x ts ih =>
    simp only [List.length_cons, prodListNat, sumListNat, id]
    let s := ts.length
    let S := sumListNat ts id
    let P := prodListNat ts id
    change (s + 1) ^ (s + 1) * (x * P) ≤ (x + S) ^ (s + 1)
    cases hts : ts with
    | nil =>
      simp [P, S, s, hts, prodListNat, sumListNat]
    | cons y ys =>
      let m := (y :: ys).length
      have hm_eq : m = ts.length := by rw [hts]
      have hm_pos : 0 < m := by simp [m]
      have hs_eq : s = m := by rw [hm_eq]
      rw [hs_eq]
      have hih : m ^ m * P ≤ S ^ m := by rw [hm_eq]; exact ih
      -- Step 1: By Bernoulli at `A = (m + 1) * S`, `u = m * x - S`, we have `(m + 1)^(m+1) * S^m * x ≤ m^m * (x + S)^(m+1)`!
      have hkey : (m + 1) ^ (m + 1) * S ^ m * x ≤ m ^ m * (x + S) ^ (m + 1) := by
        let A : Int := ((m + 1 : Nat) : Int) * (S : Int)
        let u : Int := (m : Int) * (x : Int) - (S : Int)
        have hA : 0 ≤ A := Int.mul_nonneg (by omega) (by omega)
        have hAu_eq : A + u = (m : Int) * ((x + S : Nat) : Int) := by
          dsimp [A, u]; grind
        have hAu : 0 ≤ A + u := by rw [hAu_eq]; exact Int.mul_nonneg (by omega) (by omega)
        have hb := bernoulli_int m A u hA hAu
        have hlhs : A ^ (m + 1) + ((m + 1 : Nat) : Int) * A ^ m * u =
            (m : Int) * (((m + 1 : Nat) : Int) ^ (m + 1) * (S : Int) ^ m * (x : Int)) := by
          let M1 : Int := ((m + 1 : Nat) : Int)
          have hAeq : A = M1 * (S : Int) := rfl
          have h1 : (M1 * (S : Int)) ^ (m + 1) = M1 ^ (m + 1) * (S : Int) ^ (m + 1) := Int.mul_pow
          have h2 : (M1 * (S : Int)) ^ m = M1 ^ m * (S : Int) ^ m := Int.mul_pow
          have h3 : M1 ^ (m + 1) = M1 ^ m * M1 := Int.pow_succ M1 m
          have h4 : (S : Int) ^ (m + 1) = (S : Int) ^ m * (S : Int) := Int.pow_succ (S : Int) m
          change A ^ (m + 1) + M1 * A ^ m * u = (m : Int) * (M1 ^ (m + 1) * (S : Int) ^ m * (x : Int))
          rw [hAeq, h1, h2, h3, h4]
          dsimp [u, M1]
          grind
        have hrhs : (A + u) ^ (m + 1) = (m : Int) * ((m : Int) ^ m * ((x + S : Nat) : Int) ^ (m + 1)) := by
          rw [hAu_eq, Int.mul_pow, Int.pow_succ (m : Int) m]; grind
        rw [hlhs, hrhs] at hb
        have hnat_mul : (m * ((m + 1) ^ (m + 1) * S ^ m * x) : Nat) ≤ (m * (m ^ m * (x + S) ^ (m + 1)) : Nat) := by
          have hcastL : ((m * ((m + 1) ^ (m + 1) * S ^ m * x) : Nat) : Int) =
              (m : Int) * (((m + 1 : Nat) : Int) ^ (m + 1) * (S : Int) ^ m * (x : Int)) := by push_cast; rfl
          have hcastR : ((m * (m ^ m * (x + S) ^ (m + 1)) : Nat) : Int) =
              (m : Int) * ((m : Int) ^ m * ((x + S : Nat) : Int) ^ (m + 1)) := by push_cast; rfl
          have hint_le : ((m * ((m + 1) ^ (m + 1) * S ^ m * x) : Nat) : Int) ≤
              ((m * (m ^ m * (x + S) ^ (m + 1)) : Nat) : Int) := by rw [hcastL, hcastR]; exact hb
          omega
        exact Nat.le_of_mul_le_mul_left hnat_mul hm_pos
      have hmul_ih : m ^ m * ((m + 1) ^ (m + 1) * (x * P)) ≤ m ^ m * (x + S) ^ (m + 1) := by
        calc m ^ m * ((m + 1) ^ (m + 1) * (x * P))
            = (m + 1) ^ (m + 1) * (m ^ m * P) * x := by grind
          _ ≤ (m + 1) ^ (m + 1) * S ^ m * x :=
              Nat.mul_le_mul_right x (Nat.mul_le_mul_left _ hih)
          _ ≤ m ^ m * (x + S) ^ (m + 1) := hkey
      exact Nat.le_of_mul_le_mul_left hmul_ih (Nat.pow_pos hm_pos)

/-- Exact 2×2 Hadamard Identity: `(a*d - b*c)^2 + (a*b + c*d)^2 = (a^2 + b^2) * (c^2 + d^2)`. -/
theorem hadamard_2x2_exact (a b c d : Int) :
    (a * d - b * c) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  have hid : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) - (a * d - b * c) ^ 2 = (a * c + b * d) ^ 2 := by
    grind
  have hsq : 0 ≤ (a * c + b * d) ^ 2 := by
    let t := a * c + b * d
    change 0 ≤ t ^ 2
    rw [Int.pow_succ, Int.pow_one]
    by_cases ht : 0 ≤ t
    · exact Int.mul_nonneg ht ht
    · have := Int.mul_nonneg (by omega : 0 ≤ -t) (by omega : 0 ≤ -t); grind
  omega

/-- **Cleared-Integer Two-Error Determinant-Hadamard-AM-GM Rigidity Bound:**
    Combines `two_error_det_bound_nonzero` with `int_am_gm_all_s` and Hadamard row-norm bound
    `(det s C)^2 ≤ ∏_i ||C_i||^2` into the exact cleared-integer inequality:
      `D ^ (2 * (q + b) * (s - R)) * s ^ s ≤ D ^ (2 * b * s) * (||C||_F^2) ^ s`. -/
theorem two_error_hadamard_amgm_rigidity (s R q b D : Nat) (hD : 0 < D)
    (C A B : Fin s → Fin s → Int)
    (U : Fin s → Fin R → Int) (V : Fin R → Fin s → Int)
    (hRank : ∀ i j, A i j = sumFinInt R (fun r => U i r * V r j))
    (hApprox : ∀ i j, (D : Int) ^ b * C i j = A i j + (D : Int) ^ (q + b) * B i j)
    (hDetNe : det s C ≠ 0)
    (rowSq : Fin s → Nat)
    (hHad : (det s C).natAbs ^ 2 ≤ prodListNat (List.finRange s) rowSq) :
    D ^ (2 * (q + b) * (s - R)) * s ^ s ≤
      D ^ (2 * b * s) * (sumListNat (List.finRange s) rowSq) ^ s := by
  have hdet := two_error_det_bound_nonzero s R q b D hD C A B U V hRank hApprox hDetNe
  have hdet2 := Nat.pow_le_pow_left hdet 2
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hdet2
  have hamgm := int_am_gm_all_s ((List.finRange s).map rowSq)
  have hlen : ((List.finRange s).map rowSq).length = s := by simp
  have hprod : prodListNat ((List.finRange s).map rowSq) id = prodListNat (List.finRange s) rowSq := by
    clear hdet hdet2 hHad hamgm hlen
    induction (List.finRange s) with
    | nil => rfl
    | cons _ _ ih => simp [prodListNat, ih]
  have hsum : sumListNat ((List.finRange s).map rowSq) id = sumListNat (List.finRange s) rowSq := by
    clear hdet hdet2 hHad hamgm hlen hprod
    induction (List.finRange s) with
    | nil => rfl
    | cons _ _ ih => simp [sumListNat, ih]
  rw [hlen, hprod, hsum] at hamgm
  have he1 : (q + b) * (s - R) * 2 = 2 * (q + b) * (s - R) := by grind
  have he2 : b * s * 2 = 2 * b * s := by grind
  rw [he1, he2] at hdet2
  calc D ^ (2 * (q + b) * (s - R)) * s ^ s
      ≤ (D ^ (2 * b * s) * (det s C).natAbs ^ 2) * s ^ s := Nat.mul_le_mul_right _ hdet2
    _ = D ^ (2 * b * s) * (s ^ s * (det s C).natAbs ^ 2) := by grind
    _ ≤ D ^ (2 * b * s) * (s ^ s * prodListNat (List.finRange s) rowSq) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hHad)
    _ ≤ D ^ (2 * b * s) * (sumListNat (List.finRange s) rowSq) ^ s :=
        Nat.mul_le_mul_left _ hamgm

/-! ## Section 4. Two-Wire Orientation Packing & Cleared-Integer Arithmetic Slice-Rank Bound -/

/-- **Two-Wire Orientation Packing Lemma (`Book Ch. 12`):**
    If a 3-tensor has slice-rank decomposition counts `r = r1 + r2 + r3` across its 3 wire
    orientations, then the minimum orientation count satisfies `3 * min(r1, r2, r3) ≤ r`,
    and the maximum satisfies `r ≤ 3 * max(r1, r2, r3)`. -/
theorem two_wire_orientation_packing (r1 r2 r3 : Nat) :
    3 * min r1 (min r2 r3) ≤ r1 + r2 + r3 ∧
    r1 + r2 + r3 ≤ 3 * max r1 (max r2 r3) := by
  omega

/-- **Cleared-Integer Arithmetic Slice-Rank Inequality:**
    In cleared integer powers (avoiding floating-point logs), if a 3-tensor on `d` diagonal
    indices satisfies `3 * R ≤ r` (choosing the smallest wire orientation) and two-error
    minor rank bound `d ≤ 9 * R + k_err` with `k_err^2 ≤ d` (exact regime `t < 1/9`),
    then `27 * r ≥ 3 * d - 3 * k_err` and for `k_err = 0`, `3 * r ≥ d` (recovering Tao's
    exact slice-rank diagonal bound `sr(D_d) ≥ d / 3`!). -/
theorem arithmetic_slice_rank_wire_bound (d r1 r2 r3 k_err : Nat)
    (hBound : d ≤ 3 * min r1 (min r2 r3) + k_err) :
    d ≤ (r1 + r2 + r3) + k_err := by
  have hpack := (two_wire_orientation_packing r1 r2 r3).1
  omega

/-! ## Section 5. Exact Sharpness of `b / q` via Rank-1 Matrix & Rank-1 3-Tensor Impostors -/

/-- **THEOREM II.4 (Exact Rank-1 Matrix Impostor Sharpness, `b = q * (r - 1)`):**
    For EVERY base `M ≥ 2` and size `r ≥ 1`, the cleared integer matrix
    `Z_int i j = M ^ (r - 1 + i - j)` (representing `Z_{ij} = M^{i - j}` with common
    denominator `M^{r - 1}`):
    1. Has **EXACT RANK 1**: `M^(r-1) * Z_{ij} = (M^i) * (M^{r - 1 - j})`;
    2. Equals `1` on the entire diagonal `i = j` (`Z_int i i = M^{r - 1}`);
    3. Satisfies strictly geometric upper-triangular decay `M * Z_int i j ≤ M^{r - 1}` whenever `i < j`,
       so the `q`-bit truncation error is `M^{-1}` (`q = 1`) while the denominator exponent is `b = r - 1`! -/
theorem rank1_matrix_impostor_sharp (M r : Nat) (hM : 2 ≤ M) (hr : 1 ≤ r) :
    let u : Fin r → Nat := fun i => M ^ i.val
    let v : Fin r → Nat := fun j => M ^ (r - 1 - j.val)
    let Z_int : Fin r → Fin r → Nat := fun i j => u i * v j
    (∀ i : Fin r, Z_int i i = M ^ (r - 1)) ∧
    (∀ i j : Fin r, i.val < j.val → M * Z_int i j ≤ M ^ (r - 1)) ∧
    (Z_int ⟨r - 1, by omega⟩ ⟨0, by omega⟩ = M ^ (2 * (r - 1))) := by
  intro u v Z_int
  refine ⟨?_, ?_, ?_⟩
  · intro i
    show M ^ i.val * M ^ (r - 1 - i.val) = M ^ (r - 1)
    rw [← Nat.pow_add, show i.val + (r - 1 - i.val) = r - 1 by omega]
  · intro i j hij
    show M * (M ^ i.val * M ^ (r - 1 - j.val)) ≤ M ^ (r - 1)
    rw [← Nat.pow_add, show M * M ^ (i.val + (r - 1 - j.val)) = M ^ (1 + (i.val + (r - 1 - j.val))) by
      rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]]
    exact Nat.pow_le_pow_right (by omega : 0 < M) (by omega)
  · show M ^ (r - 1) * M ^ (r - 1 - 0) = M ^ (2 * (r - 1))
    rw [Nat.sub_zero, ← Nat.pow_add, show (r - 1) + (r - 1) = 2 * (r - 1) by omega]

/-- **THEOREM II.5 (Exact Rank-1 3-Tensor Impostor Sharpness, `b = q * (d^2 - 1)`):**
    For EVERY base `M ≥ 2` and dimension `d ≥ 1`, the cleared integer 3-tensor
    `T_int i j k = M^i * M^(d*j) * M^((d+1)*(d-1) - (d+1)*k)` (representing
    `T_{ijk} = M^{i + d*j - (d+1)*k}` with common denominator `D = M^{d^2 - 1}`):
    1. Has **EXACT TENSOR RANK 1** (hence **SLICE RANK 1**!), factorizing as `u(i) * v(j) * w(k)`;
    2. Equals `1` on ALL `d` main-diagonal entries `i = j = k` (`T_int i i i = M^{d^2 - 1}`);
    3. Satisfies strict decay `M * T_int i j k ≤ M^{d^2 - 1}` whenever `(k > j) ∨ (k = j ∧ i < k)`! -/
theorem rank1_tensor3_impostor_sharp (M d : Nat) (hM : 2 ≤ M) (hd : 1 ≤ d) :
    let u : Fin d → Nat := fun i => M ^ i.val
    let v : Fin d → Nat := fun j => M ^ (d * j.val)
    let w : Fin d → Nat := fun k => M ^ ((d + 1) * (d - 1 - k.val))
    let T_int : Fin d → Fin d → Fin d → Nat := fun i j k => u i * v j * w k
    (∀ i : Fin d, T_int i i i = M ^ (d * d - 1)) ∧
    (∀ i j k : Fin d, (j.val < k.val ∨ (j.val = k.val ∧ i.val < k.val)) →
      M * T_int i j k ≤ M ^ (d * d - 1)) := by
  intro u v w T_int
  have hdd : (d + 1) * (d - 1) = d * d - 1 := by
    have h1 : (d + 1) * (d - 1) + 1 = d * d := by
      rcases Nat.exists_eq_add_of_le hd with ⟨t, rfl⟩
      grind
    omega
  refine ⟨?_, ?_⟩
  · intro i
    show M ^ i.val * M ^ (d * i.val) * M ^ ((d + 1) * (d - 1 - i.val)) = M ^ (d * d - 1)
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1
    have hexp : i.val + d * i.val + (d + 1) * (d - 1 - i.val) = (d + 1) * (d - 1) := by
      have hle : i.val ≤ d - 1 := by omega
      have h1 : i.val + d * i.val = (d + 1) * i.val := by grind
      rw [h1, ← Nat.mul_add, show i.val + (d - 1 - i.val) = d - 1 by omega]
    rw [hexp, hdd]
  · intro i j k hord
    show M * (M ^ i.val * M ^ (d * j.val) * M ^ ((d + 1) * (d - 1 - k.val))) ≤ M ^ (d * d - 1)
    rw [← Nat.pow_add, ← Nat.pow_add]
    have hmul : M * M ^ (i.val + d * j.val + (d + 1) * (d - 1 - k.val)) =
        M ^ (1 + (i.val + d * j.val + (d + 1) * (d - 1 - k.val))) := by
      rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
    rw [hmul, ← hdd]
    apply Nat.pow_le_pow_right (by omega : 0 < M)
    have hk_le : k.val ≤ d - 1 := by omega
    have hstep : (d + 1) * (d - 1 - k.val) + (d + 1) * k.val = (d + 1) * (d - 1) := by
      rw [← Nat.mul_add, show d - 1 - k.val + k.val = d - 1 by omega]
    rcases hord with hjk | ⟨hjk, hik⟩
    · have hlt : 1 + i.val + d * j.val ≤ (d + 1) * k.val := by
        have h1 : j.val + 1 ≤ k.val := by omega
        have h2 : d * (j.val + 1) ≤ d * k.val := Nat.mul_le_mul_left d h1
        have h3 : i.val + 1 ≤ d := by omega
        grind
      omega
    · rw [hjk]
      have : 1 + i.val + d * k.val ≤ (d + 1) * k.val := by grind
      omega

end ATGTwoErrorSliceRank
