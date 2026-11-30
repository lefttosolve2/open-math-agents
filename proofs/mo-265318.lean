import OMAStatements.S_mo_265318
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265318.main := by
  have h1 : ∫ t : ℝ in 0..(2 / 3 : ℝ), t ^ 2 = 8 / 81 := by
    rw [integral_pow]; norm_num
  have h2 : ∫ t : ℝ in (2 / 3 : ℝ)..1, (-2 * t ^ 2 + 4 * t - 4 / 3) = 16 / 81 := by
    have hd : ∀ t ∈ Set.uIcc (2 / 3 : ℝ) 1, HasDerivAt (fun t : ℝ => -2 / 3 * t ^ 3 + 2 * t ^ 2 - 4 / 3 * t)
        (-2 * t ^ 2 + 4 * t - 4 / 3) t := by
      intro t _
      have := (((hasDerivAt_pow 3 t).const_mul (-2 / 3 : ℝ)).add ((hasDerivAt_pow 2 t).const_mul (2 : ℝ))).sub
        ((hasDerivAt_id t).const_mul (4 / 3 : ℝ))
      exact HasDerivAt.congr_deriv (f := fun t : ℝ => -2 / 3 * t ^ 3 + 2 * t ^ 2 - 4 / 3 * t) this (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  rw [h1, h2]; norm_num
