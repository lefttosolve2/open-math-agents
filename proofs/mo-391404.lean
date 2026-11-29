import OMAStatements.S_mo_391404
import Mathlib

open EuclideanGeometry

theorem OMA.solution : type_of% @OMA.S_mo_391404.main := by
  intro A B C D
  have h1 := law_cos D A B
  have h2 := law_cos B C D
  rw [dist_comm B A, dist_comm D B] at h1
  rw [dist_comm D C] at h2
  have hc : ∀ x : ℝ, Real.cos (x / 2) ^ 2 = 1 / 2 + Real.cos x / 2 := by
    intro x
    rw [Real.cos_sq]
    congr 3
    ring
  have hs : ∀ x : ℝ, Real.sin (x / 2) ^ 2 = 1 / 2 - Real.cos x / 2 := by
    intro x
    rw [Real.sin_sq, hc]
    ring
  rw [hs, hc, hs, hc]
  constructor
  · first | linear_combination (1 / 4) * (h2 - h1) | linear_combination (1 / 4) * (h1 - h2)
  · first | linear_combination (1 / 4) * (h2 - h1) | linear_combination (1 / 4) * (h1 - h2)
