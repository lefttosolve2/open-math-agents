import OMAStatements.S_mo_255393
open OMA.S_mo_255393 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_255393.main := by
  intro Y L
  have hnorm : ∀ t : ℝ, 0 < t → ‖integrand Y L t‖ = t^(-2:ℝ) := by
    intro t ht
    have hp : ‖Complex.exp (Complex.I*((t^3/3+Y*t+L^2/(4*t) : ℝ) : ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    rw [integrand, norm_mul, hp, mul_one]
    simp [norm_div, norm_pow, Real.norm_eq_abs, abs_of_pos ht, Real.rpow_neg, Real.rpow_natCast]
  constructor
  · exact hnorm
  · intro hi
    have hi' : IntegrableOn (fun t : ℝ => ‖integrand Y L t‖) (Set.Ioo (0:ℝ) 1) := hi.norm
    have hn : IntegrableOn (fun t : ℝ => t^(-2:ℝ)) (Set.Ioo (0:ℝ) 1) := by
      apply hi'.congr_fun
      · intro t ht
        exact hnorm t ht.1
      · exact measurableSet_Ioo
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hn
    norm_num at hn