import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H3_R1

/-!
# The triangle with its centre has no completion with eight pairs at distance b

The four points are an equilateral triangle p1 p2 p3 (side b, b^2 = 3 a^2) with its centre p0
(at distance a from each corner). The centre is the centroid, so for any point y the squared
distances satisfy d1 + d2 + d3 = 3 d0 + 3 a^2. Together with the four Cayley–Menger relations of
y with three of the four points, this shows (case by case, with exact certificates) that no further
point is at distance b from any of the four. So every pair at distance b lies inside the triangle
or inside the three further points: at most 3 + 3 = 6 pairs, fewer than 8.
-/

-- Step erdos-132.R1.H1.R2.H3.R1.H1.R1.H3.R1.H3: hypothesis H3 of reduction erdos-132.R1.H1.R2.H3.R1.H1.R1.H3.R1
-- Credit: `dist_sq_eq` and `cm_of` are used from the parent reduction file (@MisterElmo; `dist_sq_eq` from @yhay81).

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)
open OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H3_R1 (dist_sq_eq cm_of)

namespace Erdos132TriCentre

set_option maxHeartbeats 4000000 in
/-- No point has a squared distance 3A to any of the four points. -/
lemma leaf (A C d0 d1 d2 d3 : ℝ) (hA : 0 < A) (hC : 3 * A < C)
    (h0 : d0 = A ∨ d0 = 3 * A ∨ d0 = C) (h1 : d1 = A ∨ d1 = 3 * A ∨ d1 = C)
    (h2 : d2 = A ∨ d2 = 3 * A ∨ d2 = C) (h3 : d3 = A ∨ d3 = 3 * A ∨ d3 = C)
    (lin : d1 + d2 + d3 = 3 * d0 + 3 * A)
    (e012 : (-2)*(A)^2*(d2) + (-2)*(A)*(A)*(3*A) + 2*(A)*(A)*(d1) + 2*(A)*(A)*(d2) + 2*(A)*(d0)*(3*A) + (-2)*(A)*(d0)*(d1) + 2*(A)*(d0)*(d2) + 2*(A)*(3*A)*(d2) + 2*(A)*(d1)*(d2) + (-2)*(A)*(d2)^2 + (-2)*(A)^2*(d1) + 2*(A)*(d0)*(3*A) + 2*(A)*(d0)*(d1) + (-2)*(A)*(d0)*(d2) + 2*(A)*(3*A)*(d1) + (-2)*(A)*(d1)^2 + 2*(A)*(d1)*(d2) + (-2)*(d0)^2*(3*A) + (-2)*(d0)*(3*A)^2 + 2*(d0)*(3*A)*(d1) + 2*(d0)*(3*A)*(d2) + (-2)*(3*A)*(d1)*(d2) = 0)
    (e013 : (-2)*(A)^2*(d3) + (-2)*(A)*(A)*(3*A) + 2*(A)*(A)*(d1) + 2*(A)*(A)*(d3) + 2*(A)*(d0)*(3*A) + (-2)*(A)*(d0)*(d1) + 2*(A)*(d0)*(d3) + 2*(A)*(3*A)*(d3) + 2*(A)*(d1)*(d3) + (-2)*(A)*(d3)^2 + (-2)*(A)^2*(d1) + 2*(A)*(d0)*(3*A) + 2*(A)*(d0)*(d1) + (-2)*(A)*(d0)*(d3) + 2*(A)*(3*A)*(d1) + (-2)*(A)*(d1)^2 + 2*(A)*(d1)*(d3) + (-2)*(d0)^2*(3*A) + (-2)*(d0)*(3*A)^2 + 2*(d0)*(3*A)*(d1) + 2*(d0)*(3*A)*(d3) + (-2)*(3*A)*(d1)*(d3) = 0)
    (e023 : (-2)*(A)^2*(d3) + (-2)*(A)*(A)*(3*A) + 2*(A)*(A)*(d2) + 2*(A)*(A)*(d3) + 2*(A)*(d0)*(3*A) + (-2)*(A)*(d0)*(d2) + 2*(A)*(d0)*(d3) + 2*(A)*(3*A)*(d3) + 2*(A)*(d2)*(d3) + (-2)*(A)*(d3)^2 + (-2)*(A)^2*(d2) + 2*(A)*(d0)*(3*A) + 2*(A)*(d0)*(d2) + (-2)*(A)*(d0)*(d3) + 2*(A)*(3*A)*(d2) + (-2)*(A)*(d2)^2 + 2*(A)*(d2)*(d3) + (-2)*(d0)^2*(3*A) + (-2)*(d0)*(3*A)^2 + 2*(d0)*(3*A)*(d2) + 2*(d0)*(3*A)*(d3) + (-2)*(3*A)*(d2)*(d3) = 0)
    (e123 : (-2)*(3*A)^2*(d3) + (-2)*(3*A)*(3*A)*(3*A) + 2*(3*A)*(3*A)*(d2) + 2*(3*A)*(3*A)*(d3) + 2*(3*A)*(d1)*(3*A) + (-2)*(3*A)*(d1)*(d2) + 2*(3*A)*(d1)*(d3) + 2*(3*A)*(3*A)*(d3) + 2*(3*A)*(d2)*(d3) + (-2)*(3*A)*(d3)^2 + (-2)*(3*A)^2*(d2) + 2*(3*A)*(d1)*(3*A) + 2*(3*A)*(d1)*(d2) + (-2)*(3*A)*(d1)*(d3) + 2*(3*A)*(3*A)*(d2) + (-2)*(3*A)*(d2)^2 + 2*(3*A)*(d2)*(d3) + (-2)*(d1)^2*(3*A) + (-2)*(d1)*(3*A)^2 + 2*(d1)*(3*A)*(d2) + 2*(d1)*(3*A)*(d3) + (-2)*(3*A)*(d2)*(d3) = 0) :
    d0 ≠ 3 * A ∧ d1 ≠ 3 * A ∧ d2 ≠ 3 * A ∧ d3 ≠ 3 * A := by
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
    rcases h3 with h3 | h3 | h3
  · subst d0 d1 d2 d3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (10) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (-36)) * (e012 - (0) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (8) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (-8)) * (e012 - (0) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (10) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (-36)) * (e012 - (2*A^2 - 2*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (8) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (-8)) * (e012 - (6*A^2 - 2*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (11/2) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (9/2)) * (e012 - (11*A^2 - 2*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (8) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (-8)) * (e012 - (0) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (6) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (12)) * (e012 - (0) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (8) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (-8)) * (e012 - (2*A^2 - 2*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (6) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (12)) * (e012 - (6*A^2 - 2*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (9/2) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (33/2)) * (e012 - (9*A^2 - 2*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (10) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (-36)) * (e012 - (2*A^2 - 2*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (8) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (-8)) * (e012 - (6*A^2 - 2*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (11/2) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (9/2)) * (e012 - (11*A^2 - 2*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (8) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (-8)) * (e012 - (2*A^2 - 2*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (6) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (12)) * (e012 - (6*A^2 - 2*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (9/2) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (33/2)) * (e012 - (9*A^2 - 2*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (11/2) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (9/2)) * (e012 - (15*A^2 - 6*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (9/2) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (33/2)) * (e012 - (21*A^2 - 6*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    exfalso
    have hk : C = (4) * A := by linarith
    have h3 : A ^ 3 = 0 := by linear_combination (1 / (18)) * (e012 - (24*A^2 - 6*A*C) * hk)
    exact (pow_pos hA 3).ne' h3
  · subst d0 d1 d2 d3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith
  · subst d0 d1 d2 d3
    exfalso; linarith
  · subst d0 d1 d2 d3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

lemma centroid (p0 p1 p2 p3 : EuclideanSpace ℝ (Fin 2)) (A : ℝ)
    (h01 : dist p0 p1 ^ 2 = A) (h02 : dist p0 p2 ^ 2 = A) (h03 : dist p0 p3 ^ 2 = A)
    (h12 : dist p1 p2 ^ 2 = 3 * A) (h13 : dist p1 p3 ^ 2 = 3 * A) (h23 : dist p2 p3 ^ 2 = 3 * A) :
    p1 0 + p2 0 + p3 0 - 3 * p0 0 = 0 ∧ p1 1 + p2 1 + p3 1 - 3 * p0 1 = 0 := by
  rw [dist_sq_eq] at h01 h02 h03 h12 h13 h23
  have hs : (p1 0 + p2 0 + p3 0 - 3 * p0 0) ^ 2 + (p1 1 + p2 1 + p3 1 - 3 * p0 1) ^ 2 = 0 := by
    linear_combination 3 * h01 + 3 * h02 + 3 * h03 - h12 - h13 - h23
  constructor
  · nlinarith [sq_nonneg (p1 0 + p2 0 + p3 0 - 3 * p0 0), sq_nonneg (p1 1 + p2 1 + p3 1 - 3 * p0 1)]
  · nlinarith [sq_nonneg (p1 0 + p2 0 + p3 0 - 3 * p0 0), sq_nonneg (p1 1 + p2 1 + p3 1 - 3 * p0 1)]

lemma lin_id (p0 p1 p2 p3 y : EuclideanSpace ℝ (Fin 2)) (A : ℝ)
    (ex : p1 0 + p2 0 + p3 0 - 3 * p0 0 = 0) (ey : p1 1 + p2 1 + p3 1 - 3 * p0 1 = 0)
    (h01 : dist p0 p1 ^ 2 = A) (h02 : dist p0 p2 ^ 2 = A) (h03 : dist p0 p3 ^ 2 = A) :
    dist p1 y ^ 2 + dist p2 y ^ 2 + dist p3 y ^ 2 = 3 * dist p0 y ^ 2 + 3 * A := by
  rw [dist_sq_eq] at h01 h02 h03
  simp only [dist_sq_eq]
  linear_combination h01 + h02 + h03 - 2 * (y 0 - p0 0) * ex - 2 * (y 1 - p0 1) * ey

lemma sq3 {x a b c : ℝ} (h : x = a ∨ x = b ∨ x = c) (hb : b ^ 2 = 3 * a ^ 2) :
    x ^ 2 = a ^ 2 ∨ x ^ 2 = 3 * a ^ 2 ∨ x ^ 2 = c ^ 2 := by
  rcases h with h | h | h <;> subst h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr rfl)

lemma off_le (x y z : EuclideanSpace ℝ (Fin 2)) : ({x, y, z} : Finset (EuclideanSpace ℝ (Fin 2))).offDiag.card ≤ 6 := by
  rw [Finset.offDiag_card]
  have h := Finset.card_le_three (a := x) (b := y) (c := z)
  generalize ({x, y, z} : Finset (EuclideanSpace ℝ (Fin 2))).card = n at h ⊢
  interval_cases n <;> norm_num

end Erdos132TriCentre

open Erdos132TriCentre in
theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H3_R1.H3 := by
  intro A a b c p0 p1 p2 p3 r1 r2 r3 ha hab hbc hb h01 h02 h03 h12 h13 h23 hPR t12 t13 t23 hA hcnt
  have hA2 : 0 < a ^ 2 := pow_pos ha 2
  have hC2 : 3 * a ^ 2 < c ^ 2 := by nlinarith
  have s01 : dist p0 p1 ^ 2 = a ^ 2 := by rw [h01]
  have s02 : dist p0 p2 ^ 2 = a ^ 2 := by rw [h02]
  have s03 : dist p0 p3 ^ 2 = a ^ 2 := by rw [h03]
  have s12 : dist p1 p2 ^ 2 = 3 * a ^ 2 := by rw [h12, hb]
  have s13 : dist p1 p3 ^ 2 = 3 * a ^ 2 := by rw [h13, hb]
  have s23 : dist p2 p3 ^ 2 = 3 * a ^ 2 := by rw [h23, hb]
  obtain ⟨ex, ey⟩ := centroid p0 p1 p2 p3 (a ^ 2) s01 s02 s03 s12 s13 s23
  have key : ∀ y, (y = r1 ∨ y = r2 ∨ y = r3) →
      dist p0 y ≠ b ∧ dist p1 y ≠ b ∧ dist p2 y ≠ b ∧ dist p3 y ≠ b := by
    intro y hy
    have g0 := sq3 (hPR p0 (by simp) y hy) hb
    have g1 := sq3 (hPR p1 (by simp) y hy) hb
    have g2 := sq3 (hPR p2 (by simp) y hy) hb
    have g3 := sq3 (hPR p3 (by simp) y hy) hb
    have L := leaf (a ^ 2) (c ^ 2) (dist p0 y ^ 2) (dist p1 y ^ 2) (dist p2 y ^ 2) (dist p3 y ^ 2)
      hA2 hC2 g0 g1 g2 g3 (lin_id p0 p1 p2 p3 y (a ^ 2) ex ey s01 s02 s03)
      (cm_of s01 s02 rfl s12 rfl rfl) (cm_of s01 s03 rfl s13 rfl rfl) (cm_of s02 s03 rfl s23 rfl rfl)
      (cm_of s12 s13 rfl s23 rfl rfl)
    refine ⟨fun h => L.1 ?_, fun h => L.2.1 ?_, fun h => L.2.2.1 ?_, fun h => L.2.2.2 ?_⟩ <;>
      rw [h, hb]
  obtain ⟨k10, k11, k12, k13⟩ := key r1 (by simp)
  obtain ⟨k20, k21, k22, k23⟩ := key r2 (by simp)
  obtain ⟨k30, k31, k32, k33⟩ := key r3 (by simp)
  have nb : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y ≠ b → dist y x ≠ b := fun x y h e => h (by rw [dist_comm]; exact e)
  have n01 : dist p0 p1 ≠ b := by rw [h01]; exact hab.ne
  have n02 : dist p0 p2 ≠ b := by rw [h02]; exact hab.ne
  have n03 : dist p0 p3 ≠ b := by rw [h03]; exact hab.ne
  have m01 := nb _ _ n01
  have m02 := nb _ _ n02
  have m03 := nb _ _ n03
  have j10 := nb _ _ k10
  have j11 := nb _ _ k11
  have j12 := nb _ _ k12
  have j13 := nb _ _ k13
  have j20 := nb _ _ k20
  have j21 := nb _ _ k21
  have j22 := nb _ _ k22
  have j23 := nb _ _ k23
  have j30 := nb _ _ k30
  have j31 := nb _ _ k31
  have j32 := nb _ _ k32
  have j33 := nb _ _ k33
  have hS : A.offDiag.filter (fun p => dist p.1 p.2 = b) ⊆
      ({p1, p2, p3} : Finset (EuclideanSpace ℝ (Fin 2))).offDiag ∪
        ({r1, r2, r3} : Finset (EuclideanSpace ℝ (Fin 2))).offDiag := by
    rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_offDiag] at hxy
    obtain ⟨⟨hx, hy, hne⟩, hd⟩ := hxy
    simp only [Finset.mem_union, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton]
    have hx' := hA x hx
    have hy' := hA y hy
    clear hA hPR key nb hcnt hx hy
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | exact absurd hd (by assumption)
      | exact Or.inl ⟨by simp, by simp, hne⟩
      | exact Or.inr ⟨by simp, by simp, hne⟩
  have hcard := (Finset.card_le_card hS).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (off_le p1 p2 p3) (off_le r1 r2 r3)))
  unfold pairMultiplicity at hcnt
  omega
