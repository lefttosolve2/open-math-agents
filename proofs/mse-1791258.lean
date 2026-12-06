import OMAStatements.S_mse_1791258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1791258.main := by
  have h1 : Real.cos (2 * Real.pi / 9) + Real.cos (4 * Real.pi / 9) = Real.cos (Real.pi / 9) := by
    rw [Real.cos_add_cos]
    have e1 : (2 * Real.pi / 9 + 4 * Real.pi / 9) / 2 = Real.pi / 3 := by ring
    have e2 : (2 * Real.pi / 9 - 4 * Real.pi / 9) / 2 = -(Real.pi / 9) := by ring
    rw [e1, e2, Real.cos_pi_div_three, Real.cos_neg]
    ring
  have hs : ∀ x : ℝ, Real.sin x ^ 2 = 1 / 2 - Real.cos (2 * x) / 2 := fun x => by
    rw [Real.sin_sq, Real.cos_sq x]
    ring
  have hc : ∀ x : ℝ, Real.cos x ^ 2 = 1 / 2 + Real.cos (2 * x) / 2 := fun x => Real.cos_sq x
  have a1 : 2 * (Real.pi / 18) = Real.pi / 9 := by ring
  have a2 : 2 * (Real.pi / 9) = 2 * Real.pi / 9 := by ring
  have a3 : 2 * (2 * Real.pi / 9) = 4 * Real.pi / 9 := by ring
  constructor
  · rw [hs, hs, hs, a1, a2, a3]
    linarith [h1]
  · rw [hc, hc, hc, a1, a2, a3]
    linarith [h1]
