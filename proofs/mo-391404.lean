import OMAStatements.S_mo_391404
import Mathlib

open EuclideanGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_391404.main := by
  intro A B C D
  have h1 := EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle D A B
  have h2 := EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle B C D
  rw [dist_comm B A] at h1
  rw [dist_comm D C, dist_comm B D] at h2
  have hc : ∀ x : ℝ, Real.cos (x / 2) ^ 2 = 1 / 2 + Real.cos x / 2 := by
    intro x
    rw [Real.cos_sq (x / 2)]
    congr 3
    ring
  have hs : ∀ x : ℝ, Real.sin (x / 2) ^ 2 = 1 / 2 - Real.cos x / 2 := by
    intro x
    rw [Real.sin_sq, hc]
    ring
  rw [hs, hc, hs, hc]
  constructor
  · linear_combination (-1/4 : ℝ) * h1 + (1/4 : ℝ) * h2
  · linear_combination (1/4 : ℝ) * h1 - (1/4 : ℝ) * h2
