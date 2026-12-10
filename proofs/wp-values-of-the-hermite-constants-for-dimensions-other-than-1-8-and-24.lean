import OMAStatements.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24
import Mathlib

open OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24 in
theorem OMA.solution : type_of% @OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.main := by
  have hdet : basisMatrix.det = -2 := by
    simp [basisMatrix, Matrix.det_fin_three]
  refine ⟨by rw [hdet]; norm_num, ?_, by norm_num [latticeNorm], ?_⟩
  · intro u v w h
    unfold latticeNorm
    have hne : (u + v) ≠ 0 ∨ (u + w) ≠ 0 ∨ (v + w) ≠ 0 := by
      by_contra hc
      push Not at hc
      obtain ⟨h1, h2, h3⟩ := hc
      have : u = 0 := by omega
      have : v = 0 := by omega
      have : w = 0 := by omega
      tauto
    have hpar : ((u + v)^2 + (u + w)^2 + (v + w)^2) % 2 = 0 := by
      have e : (u + v)^2 + (u + w)^2 + (v + w)^2 = (u+v)*(u+v) + (u+w)*(u+w) + (v+w)*(v+w) := by ring
      rw [e]
      rcases Int.emod_two_eq_zero_or_one u with h1 | h1 <;>
      rcases Int.emod_two_eq_zero_or_one v with h2 | h2 <;>
      rcases Int.emod_two_eq_zero_or_one w with h3 | h3 <;>
      simp [Int.add_emod, Int.mul_emod, h1, h2, h3]
    have hpos : 0 < (u + v)^2 + (u + w)^2 + (v + w)^2 := by
      rcases hne with h | h | h <;> positivity
    omega
  · rw [hdet]
    have : ((|(-2 : ℤ)| : ℤ) : ℝ) = 2 := by norm_num
    rw [this]
    have h2 : (0:ℝ) < 2 := by norm_num
    have h : (2:ℝ) ^ (1/3:ℝ) * 2 ^ (2/3:ℝ) = 2 := by
      rw [← Real.rpow_add h2]; norm_num
    rw [div_eq_iff (by positivity)]
    exact h.symm
