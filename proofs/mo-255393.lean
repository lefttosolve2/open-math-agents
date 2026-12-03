import OMAStatements.S_mo_255393
import Mathlib
open OMA.S_mo_255393 in
theorem OMA.solution : type_of% @OMA.S_mo_255393.main := by
  intro Y L
  have hn : ∀ t : ℝ, 0 < t → ‖integrand Y L t‖ = t ^ (-2 : ℝ) := by
    intro t ht
    unfold integrand
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, norm_one, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Real.rpow_neg ht.le, Real.rpow_two,
      one_div]
  refine ⟨hn, fun hint => ?_⟩
  have h1 : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    exact MeasureTheory.IntegrableOn.congr_fun (f := fun t => ‖integrand Y L t‖) hint.norm
      (fun t ht => hn t ht.1) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at h1
  norm_num at h1
