import OMAStatements.S_mse_2573799
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2573799.main := by
  intro f g hf hg hf0 hg0 x
  have hd : ∀ y, HasDerivAt (fun t => f t * f t + g t * g t) 0 y := by
    intro y
    exact (((hf y).mul (hf y)).add ((hg y).mul (hg y))).congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (f := fun t => f t * f t + g t * g t) (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) x 0
  simp only [hf0, hg0] at hc
  constructor <;> nlinarith [mul_self_nonneg (f x), mul_self_nonneg (g x)]
