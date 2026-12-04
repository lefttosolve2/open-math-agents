import OMAStatements.S_mo_255393
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_255393.main := by
  intro Y L
  have h1 : ∀ t : ℝ, 0 < t → ‖OMA.S_mo_255393.integrand Y L t‖ = t ^ (-2 : ℝ) := by
    intro t ht
    unfold OMA.S_mo_255393.integrand
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_div, norm_one, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Real.rpow_neg ht.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  refine ⟨h1, fun hint => ?_⟩
  have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => ‖OMA.S_mo_255393.integrand Y L t‖)
      (Set.Ioo (0 : ℝ) 1) := hint.norm
  have h3 : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    h2.congr_fun (fun t ht => h1 t ht.1) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at h3
  norm_num at h3
