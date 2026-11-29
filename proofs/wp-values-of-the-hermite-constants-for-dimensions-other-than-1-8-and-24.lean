import OMAStatements.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24
import Mathlib

open OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24 in
theorem OMA.solution :
    type_of% @OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.main := by
  have hdet : |basisMatrix.det| = 2 := by decide
  refine ⟨hdet, ?_, by decide, ?_⟩
  · intro u v w hne
    unfold latticeNorm
    by_contra hlt
    have h : (u + v) ^ 2 + (u + w) ^ 2 + (v + w) ^ 2 ≤ 1 := by linarith [not_le.1 hlt]
    have ha : -1 ≤ u + v ∧ u + v ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (u + w), sq_nonneg (v + w)]
    have hb : -1 ≤ u + w ∧ u + w ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (u + v), sq_nonneg (v + w)]
    have hc : -1 ≤ v + w ∧ v + w ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (u + v), sq_nonneg (u + w)]
    have ha' : u + v = -1 ∨ u + v = 0 ∨ u + v = 1 := by omega
    have hb' : u + w = -1 ∨ u + w = 0 ∨ u + w = 1 := by omega
    have hc' : v + w = -1 ∨ v + w = 0 ∨ v + w = 1 := by omega
    rcases ha' with e1 | e1 | e1 <;> rcases hb' with e2 | e2 | e2 <;>
      rcases hc' with e3 | e3 | e3 <;>
      first
        | omega
        | (rw [e1, e2, e3] at h; norm_num at h)
  · rw [hdet]
    have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) = 2 := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    push_cast
    rw [div_eq_iff (by positivity)]
    exact h2.symm
