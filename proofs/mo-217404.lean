import OMAStatements.S_mo_217404

open scoped BigOperators ENNReal

namespace CircleThird

/-!
The first three distributions have disjoint supports on twelve equal cells.
The fourth has constant density on each of sixty equal cells. The entries
below are unnormalized masses, so all checks on the cut positions use rationals.
-/

def q23 : Fin 12 → Fin 3 := ![2, 1, 2, 1, 0, 1, 0, 2, 0, 2, 1, 0]
def q69 : Fin 12 → ℕ := ![29, 21, 1, 13, 27, 5, 10, 8, 2, 9, 25, 29]
def q11 (i : Fin 3) (k : Fin 12) : ℕ := if q23 k = i then q69 k else 0

def q6 : Fin 60 → ℕ :=
  ![0, 0, 1233, 0, 0, 651, 0, 0, 955, 0, 0, 142, 0, 0, 0,
    0, 0, 0, 387, 0, 780, 0, 0, 780, 0, 0, 277, 0, 0, 0,
    0, 0, 0, 285, 0, 0, 319, 319, 0, 0, 0, 0, 0, 233, 0,
    0, 0, 359, 359, 0, 0, 0, 467, 830, 0, 0, 412, 412, 412, 387]

def q5 {n : ℕ} (mass : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), mass j

def q7 {n : ℕ} (mass : Fin n → ℕ) : ℕ := q5 mass n

-- Check the prefix tables once so the box enumeration can use direct lookups.
def q34 : Fin 3 → Fin 12 → ℕ :=
  ![![0, 0, 0, 0, 0, 27, 27, 37, 37, 39, 39, 39],
    ![0, 0, 21, 21, 34, 34, 39, 39, 39, 39, 39, 64],
    ![0, 29, 29, 30, 30, 30, 30, 30, 38, 38, 47, 47]]

def q39 : Fin 3 → ℕ := ![68, 64, 47]

theorem q37 (i : Fin 3) (k : Fin 12) :
    q34 i k = q5 (q11 i) k.val :=
  (by decide +kernel : ∀ i k, q34 i k = q5 (q11 i) k.val) i k

theorem q40 (i : Fin 3) : q39 i = q7 (q11 i) :=
  (by decide +kernel : ∀ i, q39 i = q7 (q11 i)) i

def q47 : Fin 60 → ℕ :=
  ![0, 0, 0, 1233, 1233, 1233, 1884, 1884, 1884, 2839, 2839, 2839,
    2981, 2981, 2981, 2981, 2981, 2981, 2981, 3368, 3368, 4148, 4148, 4148,
    4928, 4928, 4928, 5205, 5205, 5205, 5205, 5205, 5205, 5205, 5490, 5490,
    5490, 5809, 6128, 6128, 6128, 6128, 6128, 6128, 6361, 6361, 6361, 6361,
    6720, 7079, 7079, 7079, 7079, 7546, 8376, 8376, 8376, 8788, 9200, 9612]

def q50 : ℕ := 9999

theorem q44 (j : Fin 60) : q47 j = q5 q6 j.val :=
  (by decide +kernel : ∀ j, q47 j = q5 q6 j.val) j

theorem q49 : q50 = q7 q6 := by decide +kernel

def q12 {K : Type} [Min K] [Max K] [Zero K] [One K] (t : K) : K :=
  min 1 (max 0 t)

def q1 {K : Type} [Field K] [LinearOrder K] {n : ℕ}
    (mass : Fin n → ℕ) (t : K) : K :=
  ∑ j : Fin n, (mass j : K) * q12 (t - (j.val : K))

def q32 (j : Fin 4) : ℤ := if j = 0 ∨ j = 2 then -1 else 1

def q68 (c : Fin 4 → Fin 3) (p q : Fin 4) : Prop :=
  p < q ∧
    (∀ j : Fin 4, c j = c p ↔ j = p ∨ j = q) ∧
    ∀ j k : Fin 4, j ≠ p → j ≠ q → c j = c k → j = k

instance twinsDecidable (c : Fin 4 → Fin 3) (p q : Fin 4) : Decidable (q68 c p q) := by
  unfold q68
  infer_instance

theorem q63 (c : Fin 4 → Fin 3) (h : ∀ i, ∃ j, c j = i) :
    ∃ p q, q68 c p q := by
  have aux : ∀ a b c d : Fin 3, (∀ i, ∃ j : Fin 4, (![a, b, c, d] : Fin 4 → Fin 3) j = i) →
      ∃ p q, q68 ![a, b, c, d] p q := by decide +kernel
  have hvec : (![c 0, c 1, c 2, c 3] : Fin 4 → Fin 3) = c := by
    funext j
    fin_cases j <;> rfl
  simpa only [hvec] using aux (c 0) (c 1) (c 2) (c 3) (by simpa only [hvec])

def q9 (k : Fin 4 → Fin 12) (j : Fin 4) : ℚ := q32 j * (q69 (k j) : ℚ)

def q31 (k : Fin 4 → Fin 12) (r : ℕ) (i : Fin 3) : ℚ :=
  (r : ℚ) * (q39 i : ℚ) / 3 -
    ∑ j : Fin 4, (q32 j : ℚ) * (q34 i (k j) : ℚ)

def q30 (k : Fin 4 → Fin 12) (r : ℕ) (j : Fin 4) : ℚ :=
  q31 k r (q23 (k j)) / q9 k j

def q67 (k : Fin 4 → Fin 12) (p q : Fin 4) : ℚ := -q9 k p / q9 k q
def q29 (k : Fin 4 → Fin 12) (r : ℕ) (p q : Fin 4) : ℚ :=
  q31 k r (q23 (k p)) / q9 k q

def q45 (k : Fin 12) (j : Fin 5) : Fin 60 := ⟨5 * k.val + j.val, by omega⟩
def q4 (j : Fin 5) : ℚ := (j.val : ℚ) / 5
def q3 (j : Fin 5) : ℚ := ((j.val : ℚ) + 1) / 5

def q71 (m b : ℚ) (u v : Fin 5) : ℚ :=
  max (q4 u) (((if 0 < m then q4 v else q3 v) - b) / m)

def q72 (m b : ℚ) (u v : Fin 5) : ℚ :=
  min (q3 u) (((if 0 < m then q3 v else q4 v) - b) / m)

def q18 {K : Type} [Semiring K] [LinearOrder K] [FloorSemiring K]
    {n : ℕ} (hn : 0 < n) (x : K) : Fin n :=
  ⟨min ⌊x⌋₊ (n - 1), by omega⟩

def q28 (k : Fin 12) (u : Fin 5) (x : ℚ) : ℚ :=
  (q47 (q45 k u) : ℚ) + (q6 (q45 k u) : ℚ) * (5 * x - (u.val : ℚ))

def q61 (k : Fin 12) (t : ℚ) : ℚ :=
  q28 k (q18 (n := 5) (by decide) (5 * t)) t

def q51 (k : Fin 4 → Fin 12) (r : ℕ) (p q : Fin 4) : ℚ :=
  ∑ j : Fin 4, if j = p ∨ j = q then 0 else (q32 j : ℚ) * q61 (k j) (q30 k r j)

def q10 (k : Fin 4 → Fin 12) (p q : Fin 4) (u v : Fin 5)
    (m b fixed x : ℚ) : ℚ :=
  fixed + (q32 p : ℚ) * q28 (k p) u x +
    (q32 q : ℚ) * q28 (k q) v (m * x + b)

def q13 (r : ℕ) (x : ℚ) : Prop :=
  if r = 1 then (q50 : ℚ) < 3 * x else 3 * x < 2 * (q50 : ℚ)

instance strictSideDecidable (r : ℕ) (x : ℚ) : Decidable (q13 r x) := by
  unfold q13
  infer_instance

def q33 (k : Fin 4 → Fin 12) (r : ℕ) (p q : Fin 4) (u v : Fin 5) : Prop :=
  let m := q67 k p q
  let b := q29 k r p q
  let l := q71 m b u v
  let h := q72 m b u v
  let fixed := q51 k r p q
  l ≤ h → q13 r (q10 k p q u v m b fixed l) ∧
    q13 r (q10 k p q u v m b fixed h)

instance checkedBoxDecidable (k : Fin 4 → Fin 12) (r : ℕ) (p q : Fin 4) (u v : Fin 5) :
    Decidable (q33 k r p q u v) := by
  unfold q33
  infer_instance

def q43 (k : Fin 4 → Fin 12) (r : ℕ) (p q : Fin 4) : Prop :=
  ∀ j : Fin 4, j ≠ p → j ≠ q → 0 ≤ q30 k r j ∧ q30 k r j ≤ 1

instance goodKnownDecidable (k : Fin 4 → Fin 12) (r : ℕ) (p q : Fin 4) :
    Decidable (q43 k r p q) := by
  unfold q43
  infer_instance

def q21 (k : Fin 4 → Fin 12) (r : ℕ) (p q : Fin 4) : Prop :=
  k p ≠ k q ∨ q67 k p q ≠ 1 ∨ 0 ≤ q29 k r p q

instance orderedTwinDecidable (k : Fin 4 → Fin 12) (r : ℕ) (p q : Fin 4) :
    Decidable (q21 k r p q) := by
  unfold q21
  infer_instance

def q42 (a : Fin 12) : Prop :=
  ∀ b : Fin 12, a ≤ b → ∀ c : Fin 12, b ≤ c → ∀ d : Fin 12, c ≤ d → ∀ e : Fin 2,
    let k : Fin 4 → Fin 12 := ![a, b, c, d]
    let r := e.val + 1
    ∀ p q : Fin 4, q68 (q23 ∘ k) p q → q43 k r p q → q21 k r p q →
      ∀ u v : Fin 5, q33 k r p q u v

instance checkFromDecidable (a : Fin 12) : Decidable (q42 a) := by
  unfold q42
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 25000000 in
theorem q65 (a : Fin 12) : q42 a := by
  fin_cases a <;> decide +kernel

theorem q56 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : q12 t = t := by
  simp [q12, max_eq_right h0, min_eq_right h1]

theorem q46 {n : ℕ} (w : Fin n → ℕ) (k : Fin n) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    q1 w ((k.val : ℝ) + t) = (q5 w k.val : ℝ) + (w k : ℝ) * t := by
  have perIndex (j : Fin n) :
      (w j : ℝ) * q12 ((k.val : ℝ) + t - (j.val : ℝ)) =
        (if j.val < k.val then (w j : ℝ) else 0) + (if j = k then (w k : ℝ) * t else 0) := by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · have hjk : j.val < k.val := hlt
      have hreach : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hjk)
      have hu : 1 ≤ (k.val : ℝ) + t - (j.val : ℝ) := by linarith
      simp [q12, max_eq_right (show 0 ≤ (k.val : ℝ) + t - (j.val : ℝ) by linarith),
        min_eq_left hu, hjk, ne_of_lt hlt]
    · simp [q56 t h0 h1]
    · have hkj : k.val < j.val := hgt
      have hreach : (k.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hkj)
      have hu : (k.val : ℝ) + t - (j.val : ℝ) ≤ 0 := by linarith
      simp [q12, max_eq_left hu, Nat.not_lt_of_ge (Nat.le_of_lt hkj), ne_of_gt hgt]
  unfold q1 q5
  push_cast
  simp_rw [perIndex, Finset.sum_add_distrib]
  rw [← Finset.sum_filter]
  simp

theorem q57 {n : ℕ} (hn : 0 < n) : Monotone (q18 hn : ℝ → Fin n) := by
  intro x y h
  exact min_le_min_right _ (Nat.floor_mono h)

theorem q19 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [FloorSemiring K] {n : ℕ} (hn : 0 < n) {x : K} (hx : 0 ≤ x)
    (hy : x ≤ n) : 0 ≤ x - ((q18 hn x).val : K) ∧ x - ((q18 hn x).val : K) ≤ 1 := by
  have hl₀ : ((min ⌊x⌋₊ (n - 1) : ℕ) : K) ≤ (⌊x⌋₊ : K) := by
    exact_mod_cast min_le_left ⌊x⌋₊ (n - 1)
  have hl := hl₀.trans (Nat.floor_le hx)
  have hu : x ≤ ((min ⌊x⌋₊ (n - 1) : ℕ) : K) + 1 := by
    by_cases h : ⌊x⌋₊ ≤ n - 1
    · simpa [min_eq_left h] using (Nat.lt_floor_add_one x).le
    · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]
      convert hy using 1
      exact_mod_cast (show n - 1 + 1 = n by omega)
  change 0 ≤ x - ((min ⌊x⌋₊ (n - 1) : ℕ) : K) ∧
    x - ((min ⌊x⌋₊ (n - 1) : ℕ) : K) ≤ 1
  exact ⟨sub_nonneg.mpr hl, by linarith [hu]⟩

theorem q14 (k : Fin 4 → Fin 12) (j : Fin 4) : q9 k j ≠ 0 := by
  have hs : ∀ j, q32 j ≠ 0 := by decide +kernel
  have hw : ∀ k, q69 k ≠ 0 := by decide +kernel
  exact mul_ne_zero (Int.cast_ne_zero.mpr (hs j)) (Nat.cast_ne_zero.mpr (hw (k j)))

theorem q60 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ u : Fin 5, (q4 u : ℝ) ≤ x ∧ x ≤ (q3 u : ℝ) := by
  let u := q18 (n := 5) (by decide) (5 * x)
  have hb := q19 (n := 5) (by decide) (x := 5 * x) (by linarith)
    (by norm_num; linarith)
  refine ⟨u, ?_, ?_⟩ <;> dsimp [q4, q3] <;> push_cast <;>
    change 0 ≤ 5 * x - (u.val : ℝ) ∧ 5 * x - (u.val : ℝ) ≤ 1 at hb <;>
    linarith [hb.1, hb.2]

theorem q35 (k : Fin 12) (u : Fin 5) (x : ℝ)
    (hl : (q4 u : ℝ) ≤ x) (hu : x ≤ (q3 u : ℝ)) :
    q1 q6 (5 * ((k.val : ℝ) + x)) =
      (q5 q6 (q45 k u).val : ℝ) + (q6 (q45 k u) : ℝ) * (5 * x - (u.val : ℝ)) := by
  have h0 : 0 ≤ 5 * x - (u.val : ℝ) := by
    unfold q4 at hl
    push_cast at hl
    linarith
  have h1 : 5 * x - (u.val : ℝ) ≤ 1 := by
    unfold q3 at hu
    push_cast at hu
    linarith
  convert q46 q6 (q45 k u) (5 * x - (u.val : ℝ)) h0 h1 using 2
  simp [q45]
  ring

theorem q53 (k : Fin 12) (x : ℚ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (q61 k x : ℝ) = q1 q6 (5 * ((k.val : ℝ) + (x : ℝ))) := by
  let u := q18 (n := 5) (by decide) (5 * x)
  have hb := q19 (n := 5) (by decide) (x := 5 * x) (by linarith)
    (by norm_num; linarith)
  have hb₀ : 0 ≤ 5 * (x : ℝ) - (u.val : ℝ) := by exact_mod_cast hb.1
  have hb₁ : 5 * (x : ℝ) - (u.val : ℝ) ≤ 1 := by exact_mod_cast hb.2
  have hu₀ : (q4 u : ℝ) ≤ (x : ℝ) := by
    unfold q4
    push_cast
    linarith
  have hu₁ : (x : ℝ) ≤ (q3 u : ℝ) := by
    unfold q3
    push_cast
    linarith
  rw [q35 k u (x : ℝ) hu₀ hu₁]
  change (q28 k u x : ℝ) = _
  unfold q28
  simp only [q44]
  push_cast
  rfl

theorem q66 (m b : ℚ) (hm : m ≠ 0) (u v : Fin 5) (x y : ℝ)
    (hu₀ : (q4 u : ℝ) ≤ x) (hu₁ : x ≤ (q3 u : ℝ))
    (hv₀ : (q4 v : ℝ) ≤ y) (hv₁ : y ≤ (q3 v : ℝ))
    (heq : y = (m : ℝ) * x + (b : ℝ)) :
    (q71 m b u v : ℝ) ≤ x ∧ x ≤ (q72 m b u v : ℝ) := by
  rw [heq] at hv₀ hv₁
  by_cases hpositive : 0 < m
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hpositive
    unfold q71 q72
    simp only [if_pos hpositive, Rat.cast_max, Rat.cast_min, Rat.cast_div, Rat.cast_sub,
      max_le_iff, le_min_iff]
    exact ⟨⟨hu₀, (div_le_iff₀ hm').mpr (by linarith)⟩,
      ⟨hu₁, (le_div_iff₀ hm').mpr (by linarith)⟩⟩
  · have hm' : (m : ℝ) < 0 := by exact_mod_cast (lt_of_le_of_ne (le_of_not_gt hpositive) hm)
    unfold q71 q72
    simp only [if_neg hpositive, Rat.cast_max, Rat.cast_min, Rat.cast_div, Rat.cast_sub,
      max_le_iff, le_min_iff]
    exact ⟨⟨hu₀, (div_le_iff_of_neg hm').mpr (by linarith)⟩,
      ⟨hu₁, (le_div_iff_of_neg hm').mpr (by linarith)⟩⟩

noncomputable def q2 (k : Fin 4 → Fin 12) (p q : Fin 4) (u v : Fin 5)
    (m b fixed : ℚ) (x : ℝ) : ℝ :=
  (fixed : ℝ) + (q32 p : ℝ) *
    ((q5 q6 (q45 (k p) u).val : ℝ) +
      (q6 (q45 (k p) u) : ℝ) * (5 * x - (u.val : ℝ))) + (q32 q : ℝ) *
    ((q5 q6 (q45 (k q) v).val : ℝ) +
      (q6 (q45 (k q) v) : ℝ) * (5 * ((m : ℝ) * x + (b : ℝ)) - (v.val : ℝ)))

theorem q16 (k : Fin 4 → Fin 12) (p q : Fin 4) (u v : Fin 5)
    (m b fixed x : ℚ) : q2 k p q u v m b fixed (x : ℝ) = q10 k p q u v m b fixed x := by
  unfold q2 q10 q28
  simp only [q44]
  push_cast
  rfl

theorem q52 (k : Fin 4 → Fin 12) (p q : Fin 4) (u v : Fin 5)
    (m b fixed l h : ℚ) (x : ℝ) (hlo : (l : ℝ) ≤ x) (hhi : x ≤ (h : ℝ))
    (e : Fin 2) (hc₀ : q13 (e.val + 1) (q10 k p q u v m b fixed l))
    (hc₁ : q13 (e.val + 1) (q10 k p q u v m b fixed h)) :
    q2 k p q u v m b fixed x ≠ ((e.val + 1 : ℕ) : ℝ) * (q7 q6 : ℝ) / 3 := by
  have hlinear (t : ℝ) : q2 k p q u v m b fixed t =
      q2 k p q u v m b fixed 0 +
        (q2 k p q u v m b fixed 1 - q2 k p q u v m b fixed 0) * t := by
    unfold q2
    ring
  let slopeR := q2 k p q u v m b fixed 1 - q2 k p q u v m b fixed 0
  have hmono : 0 ≤ slopeR → Monotone (q2 k p q u v m b fixed) := by
    intro hs a b hab
    rw [hlinear a, hlinear b]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hab hs) _
  have hanti : slopeR ≤ 0 → Antitone (q2 k p q u v m b fixed) := by
    intro hs a b hab
    rw [hlinear a, hlinear b]
    exact add_le_add_right (mul_le_mul_of_nonpos_left hab hs) _
  have hr : e.val + 1 = 1 ∨ e.val + 1 = 2 := by omega
  rcases hr with hr | hr
  all_goals rw [hr] at hc₀ hc₁ ⊢
  · simp only [q13, if_pos rfl, q49] at hc₀ hc₁
    have ha : (q7 q6 : ℝ) < 3 * q2 k p q u v m b fixed (l : ℝ) := by
      rw [q16]
      have hc : ((q7 q6 : ℚ) : ℝ) < ((3 * q10 k p q u v m b fixed l : ℚ) : ℝ) :=
        Rat.cast_lt.mpr hc₀
      push_cast at hc
      exact hc
    have hb : (q7 q6 : ℝ) < 3 * q2 k p q u v m b fixed (h : ℝ) := by
      rw [q16]
      have hc : ((q7 q6 : ℚ) : ℝ) < ((3 * q10 k p q u v m b fixed h : ℚ) : ℝ) :=
        Rat.cast_lt.mpr hc₁
      push_cast at hc
      exact hc
    intro heq
    rw [Nat.cast_one] at heq
    rcases le_total 0 slopeR with hs | hs
    · linarith [hmono hs hlo]
    · linarith [hanti hs hhi]
  · have hne : (2 : ℕ) ≠ 1 := by decide
    simp only [q13, hne, if_false, q49] at hc₀ hc₁
    have ha : 3 * q2 k p q u v m b fixed (l : ℝ) < 2 * (q7 q6 : ℝ) := by
      rw [q16]
      have hc : ((3 * q10 k p q u v m b fixed l : ℚ) : ℝ) < ((2 * (q7 q6 : ℚ) : ℚ) : ℝ) :=
        Rat.cast_lt.mpr hc₀
      push_cast at hc
      exact hc
    have hb : 3 * q2 k p q u v m b fixed (h : ℝ) < 2 * (q7 q6 : ℝ) := by
      rw [q16]
      have hc : ((3 * q10 k p q u v m b fixed h : ℚ) : ℝ) < ((2 * (q7 q6 : ℚ) : ℚ) : ℝ) :=
        Rat.cast_lt.mpr hc₁
      push_cast at hc
      exact hc
    intro heq
    change q2 k p q u v m b fixed x = (2 : ℝ) * (q7 q6 : ℝ) / 3 at heq
    rcases le_total 0 slopeR with hs | hs
    · linarith [hmono hs hhi]
    · linarith [hanti hs hlo]


theorem q62 (p q : Fin 4) (h : p ≠ q) (f : Fin 4 → ℝ) :
    (∑ j, if j = p ∨ j = q then f j else 0) = f p + f q := by
  rw [← Finset.sum_filter]
  have heq : (Finset.univ.filter (fun j : Fin 4 => j = p ∨ j = q)) = {p, q} := by
    ext j
    simp
  simp [heq, h]

theorem q73 (p q : Fin 4) (h : p ≠ q) (f : Fin 4 → ℝ) :
    (∑ j, f j) = (∑ j, if j = p ∨ j = q then 0 else f j) + f p + f q := by
  have hdecomp (j : Fin 4) :
      f j = (if j = p ∨ j = q then 0 else f j) + (if j = p ∨ j = q then f j else 0) := by
    split <;> simp
  calc
    ∑ j, f j = ∑ j, ((if j = p ∨ j = q then 0 else f j) +
        (if j = p ∨ j = q then f j else 0)) := Finset.sum_congr rfl fun j _ => hdecomp j
    _ = _ := by rw [Finset.sum_add_distrib, q62 p q h]; ring

/-- The three disjoint distributions force one cut in each q23. The repeated
q23 leaves one free endpoint, and the fourth mass can be checked at the ends
of every interval on which it is affine. -/
theorem q54 (t : Fin 4 → ℝ) (ht : Monotone t)
    (h0 : ∀ j, 0 ≤ t j) (h1 : ∀ j, t j ≤ 12) (e : Fin 2)
    (h3 : ∀ i, (∑ j, (q32 j : ℝ) * q1 (q11 i) (t j)) =
      ((e.val + 1 : ℕ) : ℝ) * (q7 (q11 i) : ℝ) / 3)
    (h4 : (∑ j, (q32 j : ℝ) * q1 q6 (5 * t j)) =
      ((e.val + 1 : ℕ) : ℝ) * (q7 q6 : ℝ) / 3) : False := by
  let k (j : Fin 4) : Fin 12 := q18 (by decide) (t j)
  let x (j : Fin 4) := t j - (k j).val
  let r := e.val + 1
  have hk : Monotone k := (q57 (by decide)).comp ht
  have hx (j : Fin 4) : 0 ≤ x j ∧ x j ≤ 1 :=
    q19 (by decide) (h0 j) (h1 j)
  have tEq (j : Fin 4) : t j = (k j).val + x j := by dsimp [x]; ring
  have expanded (i : Fin 3) : (∑ j, if q23 (k j) = i then (q9 k j : ℝ) * x j else 0) =
      (q31 k r i : ℝ) := by
    have hterm (j : Fin 4) : (q32 j : ℝ) * q1 (q11 i) (t j) =
        (q32 j : ℝ) * (q5 (q11 i) (k j).val : ℝ) +
          (if q23 (k j) = i then (q9 k j : ℝ) * x j else 0) := by
      rw [tEq j, q46 (q11 i) (k j) (x j) (hx j).1 (hx j).2]
      by_cases hj : q23 (k j) = i <;> simp [q9, q11, hj] <;> ring
    have H := h3 i
    simp_rw [hterm, Finset.sum_add_distrib] at H
    simp only [q31, q37, q40]
    push_cast
    change _ = (r : ℝ) * (q7 (q11 i) : ℝ) / 3 at H
    linarith
  have cover (i : Fin 3) : ∃ j, (q23 ∘ k) j = i := by
    by_contra! h
    have H := expanded i
    simp only [Function.comp_apply] at h
    simp only [h, if_false, Finset.sum_const_zero, q31, q37, q40] at H
    push_cast at H
    have hdiv : (3 : ℤ) ∣ (r : ℤ) * (q7 (q11 i) : ℤ) := by
      refine ⟨∑ j : Fin 4, q32 j * (q5 (q11 i) (k j).val : ℤ), ?_⟩
      have heq : (r : ℝ) * (q7 (q11 i) : ℝ) =
          3 * (∑ j : Fin 4, (q32 j : ℝ) * (q5 (q11 i) (k j).val : ℝ)) := by linarith
      exact_mod_cast heq
    have hnondiv : ∀ e : Fin 2, ∀ i : Fin 3,
        ¬ (3 : ℤ) ∣ ((e.val + 1 : ℕ) : ℤ) * (q7 (q11 i) : ℤ) := by decide +kernel
    exact hnondiv e i hdiv
  obtain ⟨p, q, htwins⟩ := q63 (q23 ∘ k) cover
  have hpq := ne_of_lt htwins.1
  have hcoef (j : Fin 4) : (q9 k j : ℝ) ≠ 0 := by exact_mod_cast q14 k j
  have knownEq (j : Fin 4) (hp : j ≠ p) (hq : j ≠ q) : x j = (q30 k r j : ℝ) := by
    have H := expanded (q23 (k j))
    rw [Finset.sum_eq_single j] at H
    · simp only [if_pos rfl] at H
      unfold q30
      push_cast
      exact (eq_div_iff (hcoef j)).mpr ((mul_comm _ _).trans H)
    · intro l _ hlj
      have hcolor : q23 (k l) ≠ q23 (k j) := fun heq =>
        hlj ((htwins.2.2 j l hp hq heq.symm).symm)
      simp [hcolor]
    · simp
  have twinEq : x q = (q67 k p q : ℝ) * x p + (q29 k r p q : ℝ) := by
    have H := expanded (q23 (k p))
    have heq (j : Fin 4) : q23 (k j) = q23 (k p) ↔ j = p ∨ j = q := htwins.2.1 j
    simp_rw [heq] at H
    rw [q62 p q hpq] at H
    unfold q67 q29
    push_cast
    field_simp [hcoef q]
    linarith
  have hknown : q43 k r p q := by
    intro j hp hq
    have H := hx j
    rw [knownEq j hp hq] at H
    exact_mod_cast H
  have hord : q21 k r p q := by
    unfold q21
    by_contra! H
    have htwin := ht htwins.1.le
    rw [tEq p, tEq q, H.1] at htwin
    have hb : (q29 k r p q : ℝ) < 0 := by exact_mod_cast H.2.2
    have he := twinEq
    rw [H.2.1, Rat.cast_one, one_mul] at he
    linarith
  obtain ⟨u, hu₀, hu₁⟩ := q60 (hx p).1 (hx p).2
  obtain ⟨v, hv₀, hv₁⟩ := q60 (hx q).1 (hx q).2
  have hm : q67 k p q ≠ 0 := div_ne_zero (neg_ne_zero.mpr (q14 k p))
    (q14 k q)
  have ⟨hlo, hhi⟩ := q66 _ _ hm u v (x p) (x q) hu₀ hu₁ hv₀ hv₁ twinEq
  have hvec : (![k 0, k 1, k 2, k 3] : Fin 4 → Fin 12) = k := by
    funext j
    fin_cases j <;> rfl
  have hall := q65 (k 0)
  unfold q42 at hall
  have hcert := hall (k 1) (hk (by decide : (0 : Fin 4) ≤ 1))
    (k 2) (hk (by decide : (1 : Fin 4) ≤ 2)) (k 3) (hk (by decide : (2 : Fin 4) ≤ 3)) e
  dsimp only at hcert
  rw [hvec] at hcert
  have hbox := hcert p q htwins hknown hord u v
  unfold q33 at hbox
  have ⟨hl, hh⟩ := hbox (by exact_mod_cast hlo.trans hhi)
  apply q52 k p q u v _ _ _ _ _ (x p) hlo hhi e hl hh
  rw [← h4]
  have hfixed : (∑ j, if j = p ∨ j = q then 0 else (q32 j : ℝ) * q1 q6 (5 * t j)) =
      (q51 k r p q : ℝ) := by
    unfold q51
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases hp : j = p
    · simp [hp]
    by_cases hq : j = q
    · simp [hq]
    simp only [hp, hq, or_self, if_false, Rat.cast_mul, Rat.cast_intCast]
    rw [tEq j, knownEq j hp hq]
    rw [q53 (k j) (q30 k r j) (hknown j hp hq).1 (hknown j hp hq).2]
  rw [q73 p q hpq, hfixed, tEq p, tEq q, q35 _ u _ hu₀ hu₁,
    q35 _ v _ hv₀ hv₁, twinEq]
  rfl

open Set MeasureTheory



abbrev q17 := OMA.S_mo_217404.circleArc

def q8 (a b : ℝ) : Set ℝ :=
  if a ≤ b then Ioc a b else Ioc a 1 ∪ Ioc 0 b

lemma q58 {μ : Measure ℝ} [NullSingletonClass μ] (a b : ℝ) :
    q8 a b =ᵐ[μ] q17 a b := by
  by_cases h : a ≤ b
  · simpa [q8, q17, OMA.S_mo_217404.circleArc, h] using
      (Ioc_ae_eq_Icc : Ioc a b =ᵐ[μ] Icc a b)
  · simpa [q8, q17, OMA.S_mo_217404.circleArc, h] using
      (Ioc_ae_eq_Icc : Ioc a 1 =ᵐ[μ] Icc a 1).union
        (Ioc_ae_eq_Icc : Ioc 0 b =ᵐ[μ] Icc 0 b)

lemma q55 {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    Ioc (0 : ℝ) 1 \ (Ioc a 1 ∪ Ioc 0 b) = Ioc b a := by
  have ⟨ha₀, ha₁⟩ := ha
  have ⟨hb₀, hb₁⟩ := hb
  ext x
  simp only [mem_sdiff, mem_union, mem_Ioc]
  grind

lemma q41 {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    q8 a b ⊆ Ioc 0 1 := by
  have ⟨ha₀, ha₁⟩ := ha
  have ⟨hb₀, hb₁⟩ := hb
  intro x hx
  by_cases h : a ≤ b
  · simp only [q8, if_pos h, mem_Ioc] at hx ⊢
    grind
  · simp only [q8, if_neg h, mem_union, mem_Ioc] at hx ⊢
    grind

lemma q26 (a b c d : ℝ)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hc : c ∈ Icc 0 1) (hd : d ∈ Icc 0 1) :
    ∃ p q r s : ℝ, 0 ≤ p ∧ p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ 1 ∧
      (q8 a b ∪ q8 c d = Ioc p q ∪ Ioc r s ∨
        Ioc 0 1 \ (q8 a b ∪ q8 c d) = Ioc p q ∪ Ioc r s) := by
  have ⟨ha₀, ha₁⟩ := ha
  have ⟨hb₀, hb₁⟩ := hb
  have ⟨hc₀, hc₁⟩ := hc
  have ⟨hd₀, hd₁⟩ := hd
  have plain (a b c d : ℝ) (ha₀ : 0 ≤ a) (hb₁ : b ≤ 1) (hd₁ : d ≤ 1)
      (hab : a ≤ b) (hcd : c ≤ d) (hac : a ≤ c) :
      ∃ p q r s : ℝ, 0 ≤ p ∧ p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ 1 ∧
        Ioc a b ∪ Ioc c d = Ioc p q ∪ Ioc r s := by
    by_cases hbc : b ≤ c
    · exact ⟨a, b, c, d, ha₀, hab, hbc, hcd, hd₁, rfl⟩
    · have h : Ioc a b ∪ Ioc c d = Ioc a (max b d) := by
        ext x
        simp only [mem_union, mem_Ioc, le_max_iff]
        grind
      exact ⟨a, max b d, max b d, max b d, ha₀, hab.trans (le_max_left _ _), le_rfl,
        le_rfl, max_le hb₁ hd₁, by simpa using h⟩
  have mixed (a b c d : ℝ) (hc : c ∈ Icc 0 1) (hd : d ∈ Icc 0 1)
      (h : a ≤ b) (g : d < c) :
      ∃ p q r s : ℝ, 0 ≤ p ∧ p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ 1 ∧
        Ioc 0 1 \ (Ioc a b ∪ (Ioc c 1 ∪ Ioc 0 d)) = Ioc p q ∪ Ioc r s := by
    exact ⟨d, min c (max d a), min c (max d b), c, hd.1,
      le_min (le_of_lt g) (le_max_left _ _), min_le_min_left _ (max_le_max_left _ h),
      min_le_left _ _, hc.2, by
        rw [union_comm (Ioc a b), ← sdiff_sdiff, q55 hc hd]
        ext x
        simp only [mem_sdiff, mem_union, mem_Ioc, le_min_iff, le_max_iff, min_lt_iff, max_lt_iff]
        grind⟩
  by_cases hab : a ≤ b <;> by_cases hcd : c ≤ d
  · rcases le_total a c with hac | hca
    · obtain ⟨p, q, r, s, hp, hpq, hqr, hrs, hs, h⟩ := plain a b c d ha₀ hb₁ hd₁ hab hcd hac
      exact ⟨p, q, r, s, hp, hpq, hqr, hrs, hs, Or.inl (by simpa [q8, hab, hcd] using h)⟩
    · obtain ⟨p, q, r, s, hp, hpq, hqr, hrs, hs, h⟩ := plain c d a b hc₀ hd₁ hb₁ hcd hab hca
      exact ⟨p, q, r, s, hp, hpq, hqr, hrs, hs,
        Or.inl (by simpa [q8, hab, hcd, union_comm (Ioc a b)] using h)⟩
  · obtain ⟨p, q, r, s, hp, hpq, hqr, hrs, hs, h⟩ := mixed a b c d hc hd hab (lt_of_not_ge hcd)
    exact ⟨p, q, r, s, hp, hpq, hqr, hrs, hs, Or.inr (by simpa [q8, hab, hcd] using h)⟩
  · obtain ⟨p, q, r, s, hp, hpq, hqr, hrs, hs, h⟩ := mixed c d a b ha hb hcd (lt_of_not_ge hab)
    exact ⟨p, q, r, s, hp, hpq, hqr, hrs, hs,
      Or.inr (by simpa [q8, hab, hcd, union_comm (Ioc a 1 ∪ Ioc 0 b)] using h)⟩
  · let p := max b d
    let q := max p (min a c)
    refine ⟨p, q, q, q, le_trans hb₀ (le_max_left _ _), le_max_left _ _, le_rfl, le_rfl,
      max_le (max_le hb₁ hd₁) ((min_le_left _ _).trans ha₁), Or.inr ?_⟩
    simp only [q8, if_neg hab, if_neg hcd, Ioc_self, union_empty]
    ext x
    simp only [mem_sdiff, mem_union, mem_Ioc, p, q, le_max_iff,
      le_min_iff, max_lt_iff]
    grind

theorem q48 (μ : Fin 4 → Measure ℝ)
    (hprob : ∀ i, IsProbabilityMeasure (μ i)) (hatom : ∀ i, NullSingletonClass (μ i))
    (hs : ∀ i, μ i (Icc 0 1) = 1)
    (a b c d : ℝ) (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hc : c ∈ Icc 0 1) (hd : d ∈ Icc 0 1)
    (h : ∀ i, μ i (q17 a b ∪ q17 c d) = (1 : ℝ≥0∞) / 3) :
    ∃ p q r s : ℝ, 0 ≤ p ∧ p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ s ≤ 1 ∧
      ((∀ i, μ i (Ioc p q) + μ i (Ioc r s) = (1 : ℝ≥0∞) / 3) ∨
        (∀ i, μ i (Ioc p q) + μ i (Ioc r s) = (2 : ℝ≥0∞) / 3)) := by
  obtain ⟨p, q, r, s, hp, hpq, hqr, hrs, hs', hcases⟩ := q26 a b c d ha hb hc hd
  let _ (i : Fin 4) : IsProbabilityMeasure (μ i) := hprob i
  let _ (i : Fin 4) : NullSingletonClass (μ i) := hatom i
  have hm (i : Fin 4) : μ i (q8 a b ∪ q8 c d) = (1 : ℝ≥0∞) / 3 :=
    (measure_congr ((q58 a b).union (q58 c d))).trans (h i)
  have hsep : Disjoint (Ioc p q) (Ioc r s) := Set.disjoint_left.mpr fun x hx hy =>
    (not_lt_of_ge (hx.2.trans hqr)) hy.1
  have hsum (i : Fin 4) := measure_union (μ := μ i) hsep measurableSet_Ioc
  refine ⟨p, q, r, s, hp, hpq, hqr, hrs, hs', ?_⟩
  rcases hcases with hcases | hcases
  · exact Or.inl fun i => (hsum i).symm.trans ((congrArg (μ i) hcases).symm.trans (hm i))
  · refine Or.inr fun i => ?_
    have hsub := union_subset (q41 ha hb) (q41 hc hd)
    have hmeas : MeasurableSet (q8 a b ∪ q8 c d) := by
      unfold q8
      split <;> split <;> measurability
    have hfull : μ i (Ioc 0 1) = 1 := (measure_congr Ioc_ae_eq_Icc).trans (hs i)
    rw [← hsum i, ← hcases, measure_sdiff hsub hmeas.nullMeasurableSet (measure_ne_top _ _),
      hfull, hm]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_sub_of_le (by norm_num) (by simp)]
    norm_num [ENNReal.toReal_div]


open Filter

theorem q59 {n : ℕ} (w : Fin n → ℕ) : Monotone (q1 w : ℝ → ℝ) := by
  intro a b hab
  unfold q1 q12
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (min_le_min_left _ (max_le_max_left _ (sub_le_sub_right hab _))) (Nat.cast_nonneg _)

theorem q38 {n : ℕ} (w : Fin n → ℕ) :
    Continuous (fun x : ℝ => q1 w (n * x) / (q7 w : ℝ)) := by
  unfold q1 q12
  fun_prop

noncomputable def cdf {n : ℕ} (w : Fin n → ℕ) : StieltjesFunction ℝ where
  toFun x := q1 w (n * x) / (q7 w : ℝ)
  mono' _ _ hab := div_le_div_of_nonneg_right
    (q59 w (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg n))) (Nat.cast_nonneg _)
  right_continuous' _ := (q38 w).continuousAt.continuousWithinAt

theorem q64 {n : ℕ} (w : Fin n → ℕ) {x : ℝ} (hx : x ≤ 0) : cdf w x = 0 := by
  have hnx : (n : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hx
  change q1 w _ / _ = _
  have hj (j : Fin n) : (n : ℝ) * x - (j.val : ℝ) ≤ 0 :=
    sub_nonpos.mpr (hnx.trans (Nat.cast_nonneg _))
  simp [q1, q12, hj]

theorem q70 {n : ℕ} (w : Fin n → ℕ) (hw : 0 < q7 w)
    {x : ℝ} (hx : 1 ≤ x) : cdf w x = 1 := by
  have hnx : (n : ℝ) ≤ n * x := by
    simpa using mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hj (j : Fin n) : 1 ≤ (n : ℝ) * x - (j.val : ℝ) := by
    have hstep : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    linarith
  have hs : q1 w ((n : ℝ) * x) = (q7 w : ℝ) := by
    unfold q1 q12 q7 q5
    simp only [max_eq_right (zero_le_one.trans (hj _)), min_eq_left (hj _), mul_one]
    simp [Finset.filter_true_of_mem, Nat.cast_sum]
  change q1 w _ / _ = _
  rw [hs, div_self]
  exact Nat.cast_ne_zero.mpr hw.ne'

theorem q24 {n : ℕ} (w : Fin n → ℕ) (hw : 0 < q7 w) :
    IsProbabilityMeasure (cdf w).measure := by
  have hbot : Tendsto (cdf w) atBot (nhds 0) :=
    tendsto_const_nhds.congr' ((eventually_le_atBot (0 : ℝ)).mono fun _ hx => (q64 w hx).symm)
  have htop : Tendsto (cdf w) atTop (nhds 1) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun _ hx => (q70 w hw hx).symm)
  exact ⟨by rw [StieltjesFunction.measure_univ _ hbot htop]; simp⟩

theorem q20 {n : ℕ} (w : Fin n → ℕ) : NullSingletonClass (cdf w).measure := by
  refine ⟨fun a => ?_⟩
  have hc : Continuous (cdf w : ℝ → ℝ) := q38 w
  rw [StieltjesFunction.measure_singleton, hc.continuousAt.continuousWithinAt.leftLim_eq]
  simp

theorem q27 {n : ℕ} (w : Fin n → ℕ) (hw : 0 < q7 w) :
    (cdf w).measure (Icc 0 1) = 1 := by
  let := q20 w
  rw [← measure_congr (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1)), StieltjesFunction.measure_Ioc,
    q64 w le_rfl, q70 w hw le_rfl]
  simp

theorem q15 {n : ℕ} (w : Fin n → ℕ) (hw : 0 < q7 w)
    (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (e : Fin 2)
    (h : (cdf w).measure (Ioc a b) + (cdf w).measure (Ioc c d) =
      ((e.val + 1 : ℕ) : ℝ≥0∞) / 3) :
    q1 w ((n : ℝ) * b) - q1 w (n * a) +
      (q1 w (n * d) - q1 w (n * c)) =
        ((e.val + 1 : ℕ) : ℝ) * (q7 w : ℝ) / 3 := by
  have hp := congrArg ENNReal.toReal h
  rw [StieltjesFunction.measure_Ioc, StieltjesFunction.measure_Ioc,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((cdf w).mono hab)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((cdf w).mono hcd)), ENNReal.toReal_div] at hp
  simp only [ENNReal.toReal_natCast] at hp
  have hthree : (3 : ℝ≥0∞).toReal = 3 := by norm_num
  rw [hthree] at hp
  change q1 w ((n : ℝ) * b) / (q7 w : ℝ) -
    q1 w (n * a) / (q7 w : ℝ) +
    (q1 w (n * d) / (q7 w : ℝ) - q1 w (n * c) / (q7 w : ℝ)) = _ at hp
  have hn : (q7 w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
  field_simp [hn] at hp ⊢
  linarith

theorem q22 (i : Fin 3) : 0 < q7 (q11 i) := by
  fin_cases i <;> decide +kernel

theorem q25 : 0 < q7 q6 := by decide +kernel

noncomputable def q0 : Fin 4 → Measure ℝ :=
  Fin.lastCases (cdf q6).measure (fun i : Fin 3 => (cdf (q11 i)).measure)

theorem q36 (f : Fin 4 → ℝ) :
    (∑ j, (q32 j : ℝ) * f j) = f 1 - f 0 + (f 3 - f 2) := by
  have h0 : q32 0 = -1 := by decide
  have h1 : q32 1 = 1 := by decide
  have h2 : q32 2 = -1 := by decide
  have h3 : q32 3 = 1 := by decide
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  push_cast
  ring

set_option maxHeartbeats 1200000 in
theorem no_third : ¬ (∀ μ : Fin 4 → Measure ℝ,
    (∀ i, IsProbabilityMeasure (μ i)) →
    (∀ i, NullSingletonClass (μ i)) →
    (∀ i, μ i (Icc 0 1) = 1) →
    ∃ a b c d : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ c ∈ Icc 0 1 ∧ d ∈ Icc 0 1 ∧
      ∀ i, μ i (q17 a b ∪ q17 c d) = (1 : ℝ≥0∞) / 3) := by
  intro h
  have hprob (i : Fin 4) : IsProbabilityMeasure (q0 i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change IsProbabilityMeasure (q0 (Fin.last 3))
      simpa only [q0, Fin.lastCases_last] using q24 q6 q25
    · simpa only [q0, Fin.lastCases_castSucc] using q24 (q11 j) (q22 j)
  have hatom (i : Fin 4) : NullSingletonClass (q0 i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change NullSingletonClass (q0 (Fin.last 3))
      simpa only [q0, Fin.lastCases_last] using q20 q6
    · simpa only [q0, Fin.lastCases_castSucc] using q20 (q11 j)
  have hs (i : Fin 4) : q0 i (Icc 0 1) = 1 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change q0 (Fin.last 3) (Icc 0 1) = 1
      simpa only [q0, Fin.lastCases_last] using q27 q6 q25
    · simpa only [q0, Fin.lastCases_castSucc] using q27 (q11 j) (q22 j)
  obtain ⟨a, b, c, d, ha, hb, hc, hd, harc⟩ := h q0 hprob hatom hs
  obtain ⟨p, q, r, s, hp, hpq, hqr, hrs, hs', htwo⟩ :=
    q48 q0 hprob hatom hs a b c d ha hb hc hd harc
  obtain ⟨e, he⟩ : ∃ e : Fin 2, ∀ i, q0 i (Ioc p q) +
      q0 i (Ioc r s) = ((e.val + 1 : ℕ) : ℝ≥0∞) / 3 := by
    rcases htwo with htwo | htwo
    · exact ⟨0, by simpa using htwo⟩
    · exact ⟨1, by simpa using htwo⟩
  let t : Fin 4 → ℝ := ![12 * p, 12 * q, 12 * r, 12 * s]
  have ht : Monotone t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t] <;> linarith
  have h0 (j : Fin 4) : 0 ≤ t j := by fin_cases j <;> simp [t] <;> linarith
  have h1 (j : Fin 4) : t j ≤ 12 := by fin_cases j <;> simp [t] <;> linarith
  refine q54 t ht h0 h1 e (fun i => ?_) ?_
  · have hmass := he i.castSucc
    simp only [q0, Fin.lastCases_castSucc] at hmass
    have hscore := q15 (q11 i) (q22 i) p q r s hpq hrs e hmass
    rw [q36]
    change q1 (q11 i) (12 * q) - q1 (q11 i) (12 * p) +
      (q1 (q11 i) (12 * s) - q1 (q11 i) (12 * r)) = _
    simpa only [Nat.cast_ofNat] using hscore
  · have hmass := he (Fin.last 3)
    simp only [q0, Fin.lastCases_last] at hmass
    have hscore := q15 q6 q25 p q r s hpq hrs e hmass
    have hscale (x : ℝ) : 5 * (12 * x) = (60 : ℝ) * x := by ring
    rw [q36]
    change q1 q6 (5 * (12 * q)) - q1 q6 (5 * (12 * p)) +
      (q1 q6 (5 * (12 * s)) - q1 q6 (5 * (12 * r))) = _
    simpa only [hscale, Nat.cast_ofNat] using hscore

end CircleThird

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217404.main) := CircleThird.no_third
