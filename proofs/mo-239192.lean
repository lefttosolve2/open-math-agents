import OMAStatements.S_mo_239192
import Mathlib

open OMA.S_mo_239192

namespace OMA.P_mo_239192

/-- Two crossing segments `AC` and `BD` (they meet at `A + s (C - A) = B + t (D - B)`): if the four
sides of the quadrilateral `ABCD` have squared length at least `1`, then `AC² + BD² ≥ 4`. -/
theorem cross (ax ay bx bY cx cy dx dy s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hx : ax + s * (cx - ax) = bx + t * (dx - bx))
    (hy : ay + s * (cy - ay) = bY + t * (dy - bY))
    (h1 : 1 ≤ (ax - bx) ^ 2 + (ay - bY) ^ 2) (h2 : 1 ≤ (bx - cx) ^ 2 + (bY - cy) ^ 2)
    (h3 : 1 ≤ (cx - dx) ^ 2 + (cy - dy) ^ 2) (h4 : 1 ≤ (dx - ax) ^ 2 + (dy - ay) ^ 2) :
    4 ≤ ((ax - cx) ^ 2 + (ay - cy) ^ 2) + ((bx - dx) ^ 2 + (bY - dy) ^ 2) := by
  have key : ((ax - cx) ^ 2 + (ay - cy) ^ 2) + ((bx - dx) ^ 2 + (bY - dy) ^ 2) =
      (2 - s - t) * ((ax - bx) ^ 2 + (ay - bY) ^ 2) + (1 + s - t) * ((bx - cx) ^ 2 + (bY - cy) ^ 2)
      + (s + t) * ((cx - dx) ^ 2 + (cy - dy) ^ 2) + (1 + t - s) * ((dx - ax) ^ 2 + (dy - ay) ^ 2) := by
    linear_combination
      (-(4 * ((ax - bx) + (t * (dx - bx) - s * (cx - ax)))
        + 2 * ((1 + 2 * s) * (cx - ax) - (1 + 2 * t) * (dx - bx)))) * hx
      + (-(4 * ((ay - bY) + (t * (dy - bY) - s * (cy - ay)))
        + 2 * ((1 + 2 * s) * (cy - ay) - (1 + 2 * t) * (dy - bY)))) * hy
  rw [key]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 - s - t) (by linarith : (0:ℝ) ≤ (ax - bx) ^ 2 + (ay - bY) ^ 2 - 1),
    mul_nonneg (by linarith : (0:ℝ) ≤ 1 + s - t) (by linarith : (0:ℝ) ≤ (bx - cx) ^ 2 + (bY - cy) ^ 2 - 1),
    mul_nonneg (by linarith : (0:ℝ) ≤ s + t) (by linarith : (0:ℝ) ≤ (cx - dx) ^ 2 + (cy - dy) ^ 2 - 1),
    mul_nonneg (by linarith : (0:ℝ) ≤ 1 + t - s) (by linarith : (0:ℝ) ≤ (dx - ax) ^ 2 + (dy - ay) ^ 2 - 1)]

theorem aux3 (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) : 3 ≤ a ^ 2 + b ^ 2 + a * b := by
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)]

theorem core (ux uy vx vy wx wy α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs : α + β + γ = 1) (zx : α * ux + β * vx + γ * wx = 0) (zy : α * uy + β * vy + γ * wy = 0)
    (h1 : 1 ≤ ux ^ 2 + uy ^ 2) (h2 : 1 ≤ vx ^ 2 + vy ^ 2) (h3 : 1 ≤ wx ^ 2 + wy ^ 2)
    (c1 : (ux - vx) ^ 2 + (uy - vy) ^ 2 < 3) (c2 : (vx - wx) ^ 2 + (vy - wy) ^ 2 < 3)
    (c3 : (wx - ux) ^ 2 + (wy - uy) ^ 2 < 3) : False := by
  obtain ⟨a, ha2, ha0⟩ : ∃ a : ℝ, a ^ 2 = ux ^ 2 + uy ^ 2 ∧ 0 ≤ a :=
    ⟨_, Real.sq_sqrt (by positivity), Real.sqrt_nonneg _⟩
  obtain ⟨b, hb2, hb0⟩ : ∃ b : ℝ, b ^ 2 = vx ^ 2 + vy ^ 2 ∧ 0 ≤ b :=
    ⟨_, Real.sq_sqrt (by positivity), Real.sqrt_nonneg _⟩
  obtain ⟨c, hc2, hc0⟩ : ∃ c : ℝ, c ^ 2 = wx ^ 2 + wy ^ 2 ∧ 0 ≤ c :=
    ⟨_, Real.sq_sqrt (by positivity), Real.sqrt_nonneg _⟩
  have ha1 : 1 ≤ a := by nlinarith
  have hb1 : 1 ≤ b := by nlinarith
  have hc1 : 1 ≤ c := by nlinarith
  have p1 : 0 < 2 * (ux * vx + uy * vy) + a * b := by
    have e : (ux - vx) ^ 2 + (uy - vy) ^ 2 = a ^ 2 + b ^ 2 - 2 * (ux * vx + uy * vy) := by
      rw [ha2, hb2]; ring
    linarith [aux3 a b ha1 hb1]
  have p2 : 0 < 2 * (vx * wx + vy * wy) + b * c := by
    have e : (vx - wx) ^ 2 + (vy - wy) ^ 2 = b ^ 2 + c ^ 2 - 2 * (vx * wx + vy * wy) := by
      rw [hb2, hc2]; ring
    linarith [aux3 b c hb1 hc1]
  have p3 : 0 < 2 * (wx * ux + wy * uy) + c * a := by
    have e : (wx - ux) ^ 2 + (wy - uy) ^ 2 = c ^ 2 + a ^ 2 - 2 * (wx * ux + wy * uy) := by
      rw [hc2, ha2]; ring
    linarith [aux3 c a hc1 ha1]
  have E : (α * a) ^ 2 + (β * b) ^ 2 + (γ * c) ^ 2 - (α * a) * (β * b) - (β * b) * (γ * c)
      - (γ * c) * (α * a) + α * β * (2 * (ux * vx + uy * vy) + a * b)
      + β * γ * (2 * (vx * wx + vy * wy) + b * c) + γ * α * (2 * (wx * ux + wy * uy) + c * a) = 0 := by
    linear_combination (α * ux + β * vx + γ * wx) * zx + (α * uy + β * vy + γ * wy) * zy
      + α ^ 2 * ha2 + β ^ 2 * hb2 + γ ^ 2 * hc2
  have Q : 0 ≤ (α * a) ^ 2 + (β * b) ^ 2 + (γ * c) ^ 2 - (α * a) * (β * b) - (β * b) * (γ * c)
      - (γ * c) * (α * a) := by
    nlinarith [sq_nonneg (α * a - β * b), sq_nonneg (β * b - γ * c), sq_nonneg (γ * c - α * a)]
  have n1 := mul_nonneg (mul_nonneg hα hβ) p1.le
  have n2 := mul_nonneg (mul_nonneg hβ hγ) p2.le
  have n3 := mul_nonneg (mul_nonneg hγ hα) p3.le
  have sa : 0 < (α * a) ^ 2 + (β * b) ^ 2 + (γ * c) ^ 2 := by
    rcases hα.eq_or_lt with h0 | h0
    · rcases hβ.eq_or_lt with h0' | h0'
      · have : 0 < γ := by linarith
        have := mul_pos this (by linarith : (0:ℝ) < c)
        positivity
      · have := mul_pos h0' (by linarith : (0:ℝ) < b)
        positivity
    · have := mul_pos h0 (by linarith : (0:ℝ) < a)
      positivity
  rcases hα.eq_or_lt with h0 | h0 <;> rcases hβ.eq_or_lt with h0' | h0' <;>
    rcases hγ.eq_or_lt with h0'' | h0''
  · linarith
  · rw [← h0, ← h0'] at E sa
    ring_nf at E sa
    linarith
  · rw [← h0, ← h0''] at E sa
    ring_nf at E sa
    linarith
  · linarith [mul_pos (mul_pos h0' h0'') p2]
  · rw [← h0', ← h0''] at E sa
    ring_nf at E sa
    linarith
  · linarith [mul_pos (mul_pos h0'' h0) p3]
  · linarith [mul_pos (mul_pos h0 h0') p1]
  · linarith [mul_pos (mul_pos h0 h0') p1]

/-- A point `D = α A + β B + γ C` of the triangle `ABC` at squared distance at least `1` from its
vertices sees one side under an angle of at least `120°`, so that side has squared length `≥ 3`. -/
theorem tri (ax ay bx bY cx cy dx dy α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs : α + β + γ = 1) (hx : dx = α * ax + β * bx + γ * cx) (hy : dy = α * ay + β * bY + γ * cy)
    (h1 : 1 ≤ (dx - ax) ^ 2 + (dy - ay) ^ 2) (h2 : 1 ≤ (dx - bx) ^ 2 + (dy - bY) ^ 2)
    (h3 : 1 ≤ (dx - cx) ^ 2 + (dy - cy) ^ 2) :
    3 ≤ (ax - bx) ^ 2 + (ay - bY) ^ 2 ∨ 3 ≤ (bx - cx) ^ 2 + (bY - cy) ^ 2 ∨
      3 ≤ (cx - ax) ^ 2 + (cy - ay) ^ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2, c3⟩ := hc
  refine core (ax - dx) (ay - dy) (bx - dx) (bY - dy) (cx - dx) (cy - dy) α β γ hα hβ hγ hs
    (by linear_combination -hx - dx * hs) (by linear_combination -hy - dy * hs)
    (by nlinarith) (by nlinarith) (by nlinarith) (by ring_nf; ring_nf at c1; linarith)
    (by ring_nf; ring_nf at c2; linarith) (by ring_nf; ring_nf at c3; linarith)

/-- Squared distance between the points `i` and `j` with coordinates `x`, `y`. -/
def Q (x y : Fin 4 → ℝ) (i j : Fin 4) : ℝ := (x i - x j) ^ 2 + (y i - y j) ^ 2

theorem sorted_case (x y l : Fin 4 → ℝ) (hm : Monotone l) (hl : l ≠ 0) (hs : ∑ i, l i = 0)
    (hx : ∑ i, l i * x i = 0) (hy : ∑ i, l i * y i = 0) (hQ : ∀ i j, i ≠ j → 1 ≤ Q x y i j) :
    4 ≤ Q x y 0 1 + Q x y 2 3 ∨ 4 ≤ Q x y 0 2 + Q x y 1 3 ∨ 4 ≤ Q x y 0 3 + Q x y 1 2 := by
  simp only [Fin.sum_univ_four] at hs hx hy
  have m01 : l 0 ≤ l 1 := hm (by decide)
  have m12 : l 1 ≤ l 2 := hm (by decide)
  have m23 : l 2 ≤ l 3 := hm (by decide)
  have q01 := hQ 0 1 (by decide)
  have q02 := hQ 0 2 (by decide)
  have q03 := hQ 0 3 (by decide)
  have q12 := hQ 1 2 (by decide)
  have q13 := hQ 1 3 (by decide)
  have q23 := hQ 2 3 (by decide)
  have sym : ∀ i j, Q x y i j = Q x y j i := fun i j => by unfold Q; ring
  have l0 : l 0 < 0 := by
    by_contra h
    push Not at h
    exact hl (funext fun i => by fin_cases i <;> simp <;> linarith)
  have l3 : 0 < l 3 := by
    by_contra h
    push Not at h
    exact hl (funext fun i => by fin_cases i <;> simp <;> linarith)
  rcases le_or_gt (l 2) 0 with h2 | h2
  · -- only `l 3` is positive: point 3 lies in the triangle 0 1 2
    have r := tri (x 0) (y 0) (x 1) (y 1) (x 2) (y 2) (x 3) (y 3) (-l 0 / l 3) (-l 1 / l 3)
      (-l 2 / l 3) (div_nonneg (by linarith) l3.le) (div_nonneg (by linarith) l3.le)
      (div_nonneg (by linarith) l3.le) (by field_simp; linarith)
      (by field_simp; linarith) (by field_simp; linarith)
      (hQ 3 0 (by decide)) (hQ 3 1 (by decide)) (hQ 3 2 (by decide))
    rcases r with r | r | r
    · left; unfold Q at *; linarith
    · right; right; unfold Q at *; linarith
    · right; left; unfold Q at *; linarith
  rcases le_or_gt 0 (l 1) with h1 | h1
  · -- only `l 0` is negative: point 0 lies in the triangle 1 2 3
    have h0' : -l 0 ≠ 0 := by linarith
    have r := tri (x 1) (y 1) (x 2) (y 2) (x 3) (y 3) (x 0) (y 0) (l 1 / -l 0) (l 2 / -l 0)
      (l 3 / -l 0) (div_nonneg h1 (by linarith)) (div_nonneg h2.le (by linarith))
      (div_nonneg l3.le (by linarith))
      (by rw [show l 1 / -l 0 + l 2 / -l 0 + l 3 / -l 0 = (l 1 + l 2 + l 3) / -l 0 by ring,
            show l 1 + l 2 + l 3 = -l 0 by linarith, div_self h0'])
      (by rw [show l 1 / -l 0 * x 1 + l 2 / -l 0 * x 2 + l 3 / -l 0 * x 3
              = (l 1 * x 1 + l 2 * x 2 + l 3 * x 3) / -l 0 by ring,
            show l 1 * x 1 + l 2 * x 2 + l 3 * x 3 = -l 0 * x 0 by linarith,
            mul_div_cancel_left₀ _ h0'])
      (by rw [show l 1 / -l 0 * y 1 + l 2 / -l 0 * y 2 + l 3 / -l 0 * y 3
              = (l 1 * y 1 + l 2 * y 2 + l 3 * y 3) / -l 0 by ring,
            show l 1 * y 1 + l 2 * y 2 + l 3 * y 3 = -l 0 * y 0 by linarith,
            mul_div_cancel_left₀ _ h0'])
      (hQ 0 1 (by decide)) (hQ 0 2 (by decide)) (hQ 0 3 (by decide))
    rcases r with r | r | r
    · right; right; unfold Q at *; linarith
    · left; unfold Q at *; linarith
    · right; left; unfold Q at *; linarith
  · -- segments 0 1 and 2 3 cross
    have hM : 0 < l 2 + l 3 := by linarith
    have r := cross (x 0) (y 0) (x 2) (y 2) (x 1) (y 1) (x 3) (y 3) (-l 1 / (l 2 + l 3))
      (l 3 / (l 2 + l 3)) (div_nonneg (by linarith) hM.le) (by rw [div_le_one hM]; linarith)
      (div_nonneg l3.le hM.le) (by rw [div_le_one hM]; linarith)
      (by field_simp; linear_combination -hx + x 0 * hs) (by field_simp; linear_combination -hy + y 0 * hs)
      (hQ 0 2 (by decide)) (hQ 2 1 (by decide)) (hQ 1 3 (by decide)) (hQ 3 0 (by decide))
    left; unfold Q at *; linarith

theorem dep (x y : Fin 4 → ℝ) (h01 : 1 ≤ Q x y 1 0) :
    ∃ l : Fin 4 → ℝ, l ≠ 0 ∧ ∑ i, l i = 0 ∧ ∑ i, l i * x i = 0 ∧ ∑ i, l i * y i = 0 := by
  set ux := x 1 - x 0
  set uy := y 1 - y 0
  set vx := x 2 - x 0
  set vy := y 2 - y 0
  set wx := x 3 - x 0
  set wy := y 3 - y 0
  by_cases hd : ux * vy - uy * vx = 0
  · refine ⟨![(vx * ux + vy * uy) - (ux * ux + uy * uy), -(vx * ux + vy * uy),
      ux * ux + uy * uy, 0], ?_, ?_, ?_, ?_⟩
    · intro h
      have := congrFun h 2
      simp only [Matrix.cons_val, Pi.zero_apply] at this
      unfold Q at h01
      nlinarith
    · simp only [Fin.sum_univ_four, Matrix.cons_val]; ring
    · simp only [Fin.sum_univ_four, Matrix.cons_val]
      linear_combination (-uy) * hd
    · simp only [Fin.sum_univ_four, Matrix.cons_val]
      linear_combination ux * hd
  · refine ⟨![-((vx * wy - vy * wx) - (ux * wy - uy * wx) + (ux * vy - uy * vx)),
      vx * wy - vy * wx, -(ux * wy - uy * wx), ux * vy - uy * vx], ?_, ?_, ?_, ?_⟩
    · intro h
      have := congrFun h 3
      simp only [Matrix.cons_val, Pi.zero_apply] at this
      exact hd this
    · simp only [Fin.sum_univ_four, Matrix.cons_val]; ring
    · simp only [Fin.sum_univ_four, Matrix.cons_val, ux, uy, vx, vy, wx, wy]; ring
    · simp only [Fin.sum_univ_four, Matrix.cons_val, ux, uy, vx, vy, wx, wy]; ring

theorem pair_sqrt (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (h : 4 ≤ A + B) :
    1 + Real.sqrt 3 ≤ Real.sqrt A + Real.sqrt B := by
  have a2 := Real.sq_sqrt (by linarith : (0:ℝ) ≤ A)
  have b2 := Real.sq_sqrt (by linarith : (0:ℝ) ≤ B)
  have a1 : 1 ≤ Real.sqrt A := Real.one_le_sqrt.mpr hA
  have b1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB
  have s3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have s0 := Real.sqrt_nonneg 3
  nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)]

theorem from_match (x y : Fin 4 → ℝ) (hQ : ∀ i j, i ≠ j → 1 ≤ Q x y i j)
    (h : 4 ≤ Q x y 0 1 + Q x y 2 3 ∨ 4 ≤ Q x y 0 2 + Q x y 1 3 ∨ 4 ≤ Q x y 0 3 + Q x y 1 2) :
    16 ≤ ∑ i, ∑ j, Q x y i j ∧ 2 * (5 + Real.sqrt 3) ≤ ∑ i, ∑ j, Real.sqrt (Q x y i j) := by
  have sym : ∀ i j, Q x y i j = Q x y j i := fun i j => by unfold Q; ring
  have dia : ∀ i, Q x y i i = 0 := fun i => by unfold Q; ring
  have q01 := hQ 0 1 (by decide)
  have q02 := hQ 0 2 (by decide)
  have q03 := hQ 0 3 (by decide)
  have q12 := hQ 1 2 (by decide)
  have q13 := hQ 1 3 (by decide)
  have q23 := hQ 2 3 (by decide)
  simp only [Fin.sum_univ_four]
  rw [sym 1 0, sym 2 0, sym 3 0, sym 2 1, sym 3 1, sym 3 2, dia 0, dia 1, dia 2, dia 3,
    Real.sqrt_zero]
  have r01 := Real.one_le_sqrt.mpr q01
  have r02 := Real.one_le_sqrt.mpr q02
  have r03 := Real.one_le_sqrt.mpr q03
  have r12 := Real.one_le_sqrt.mpr q12
  have r13 := Real.one_le_sqrt.mpr q13
  have r23 := Real.one_le_sqrt.mpr q23
  rcases h with h | h | h
  · have := pair_sqrt _ _ q01 q23 h
    constructor <;> linarith
  · have := pair_sqrt _ _ q02 q13 h
    constructor <;> linarith
  · have := pair_sqrt _ _ q03 q12 h
    constructor <;> linarith

theorem key (x y : Fin 4 → ℝ) (hQ : ∀ i j, i ≠ j → 1 ≤ Q x y i j) :
    16 ≤ ∑ i, ∑ j, Q x y i j ∧ 2 * (5 + Real.sqrt 3) ≤ ∑ i, ∑ j, Real.sqrt (Q x y i j) := by
  obtain ⟨l, hl, hs, hx, hy⟩ := dep x y (hQ 1 0 (by decide))
  set σ := Tuple.sort l
  have hm : Monotone (l ∘ σ) := Tuple.monotone_sort l
  have hQ' : ∀ i j, i ≠ j → 1 ≤ Q (x ∘ σ) (y ∘ σ) i j :=
    fun i j hij => hQ (σ i) (σ j) (σ.injective.ne hij)
  have hl' : l ∘ σ ≠ 0 := by
    intro h
    apply hl
    funext i
    have := congrFun h (σ.symm i)
    simpa using this
  have hs' : ∑ i, (l ∘ σ) i = 0 := by rw [← hs]; exact Equiv.sum_comp σ l
  have hx' : ∑ i, (l ∘ σ) i * (x ∘ σ) i = 0 := by
    rw [← hx]; exact Equiv.sum_comp σ (fun i => l i * x i)
  have hy' : ∑ i, (l ∘ σ) i * (y ∘ σ) i = 0 := by
    rw [← hy]; exact Equiv.sum_comp σ (fun i => l i * y i)
  have r := from_match _ _ hQ' (sorted_case _ _ _ hm hl' hs' hx' hy' hQ')
  have t1 : ∑ i, ∑ j, Q (x ∘ σ) (y ∘ σ) i j = ∑ i, ∑ j, Q x y i j := by
    rw [← Equiv.sum_comp σ (fun i => ∑ j, Q x y i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Equiv.sum_comp σ (fun j => Q x y (σ i) j)
  have t2 : ∑ i, ∑ j, Real.sqrt (Q (x ∘ σ) (y ∘ σ) i j) = ∑ i, ∑ j, Real.sqrt (Q x y i j) := by
    rw [← Equiv.sum_comp σ (fun i => ∑ j, Real.sqrt (Q x y i j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Equiv.sum_comp σ (fun j => Real.sqrt (Q x y (σ i) j))
  rw [t1, t2] at r
  exact r

theorem distQ (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem lower (a b c d : EuclideanSpace ℝ (Fin 2)) (h1 : 1 ≤ dist a b) (h2 : 1 ≤ dist a c)
    (h3 : 1 ≤ dist a d) (h4 : 1 ≤ dist b c) (h5 : 1 ≤ dist b d) (h6 : 1 ≤ dist c d) :
    8 ≤ dist a b ^ 2 + dist a c ^ 2 + dist a d ^ 2 + dist b c ^ 2 + dist b d ^ 2 + dist c d ^ 2 ∧
    5 + Real.sqrt 3 ≤ dist a b + dist a c + dist a d + dist b c + dist b d + dist c d := by
  let P : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![a, b, c, d]
  let x : Fin 4 → ℝ := fun i => P i 0
  let y : Fin 4 → ℝ := fun i => P i 1
  have e : ∀ i j, dist (P i) (P j) = Real.sqrt (Q x y i j) := fun i j => distQ _ _
  have hd : ∀ i j, i ≠ j → 1 ≤ dist (P i) (P j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
      | (rw [dist_comm]; first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6)
  have hQ : ∀ i j, i ≠ j → 1 ≤ Q x y i j := fun i j hij => by
    have := hd i j hij
    rw [e] at this
    exact Real.one_le_sqrt.mp this
  obtain ⟨k1, k2⟩ := key x y hQ
  have e2 : ∀ i j, Q x y i j = dist (P i) (P j) ^ 2 := fun i j => by
    rw [e, Real.sq_sqrt (by unfold Q; positivity)]
  simp only [← e, Fin.sum_univ_four] at k2
  simp only [e2, Fin.sum_univ_four] at k1
  simp only [P, Matrix.cons_val, dist_self] at k1 k2
  rw [dist_comm b a, dist_comm c a, dist_comm d a, dist_comm c b, dist_comm d b,
    dist_comm d c] at k1 k2
  constructor <;> linarith

end OMA.P_mo_239192

open OMA.P_mo_239192 in
theorem OMA.solution : type_of% @OMA.S_mo_239192.main := by
  refine ⟨⟨⟨!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1], !₂[(1 : ℝ), 1], ?_⟩, ?_⟩,
    ⟨⟨!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0], !₂[1 / 2, Real.sqrt 3 / 2], !₂[3 / 2, Real.sqrt 3 / 2], ?_⟩, ?_⟩⟩
  · simp only [distQ]
    norm_num
  · rintro s ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, rfl⟩
    exact (lower a b c d h1 h2 h3 h4 h5 h6).1
  · have s3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have h34 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, s3]; norm_num
    simp only [distQ]
    norm_num
    rw [h34]
    norm_num
    ring
  · rintro s ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, rfl⟩
    simp only [pow_one]
    exact (lower a b c d h1 h2 h3 h4 h5 h6).2
