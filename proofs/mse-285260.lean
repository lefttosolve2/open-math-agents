import OMAStatements.S_mse_285260
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_285260.main := by
  intro x₁ x₂ hlt h1 h2
  have hr : Real.sqrt 76 ^ 2 = 76 := Real.sq_sqrt (by norm_num)
  generalize Real.sqrt 76 = r at hr h1 h2
  have hs : x₁ + x₂ = r / 5 := by
    have hm : (x₁ - x₂) * (25 * (x₁ + x₂) - 5 * r) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp hm with h | h
    · exfalso
      linarith
    · linarith
  have hp : x₁ * x₂ = 3 / 5 := by
    have hx : x₂ = r / 5 - x₁ := by linarith
    rw [hx]
    linear_combination (-1 / 25 : ℝ) * h1
  have e : x₁ ^ 6 + x₂ ^ 6 = ((x₁ + x₂) ^ 2 - 2 * (x₁ * x₂)) ^ 3 -
      3 * (x₁ * x₂) ^ 2 * ((x₁ + x₂) ^ 2 - 2 * (x₁ * x₂)) := by ring
  have hr5 : (r / 5) ^ 2 = 76 / 25 := by
    rw [div_pow, hr]
    norm_num
  rw [e, hs, hp, hr5]
  norm_num
