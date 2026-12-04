import OMAStatements.S_mo_255393

namespace OMA.P_mo_255393

open OMA.S_mo_255393

theorem solution : ∀ Y L : ℝ,
  (∀ t : ℝ, 0 < t → ‖integrand Y L t‖ = t^(-2:ℝ)) ∧
  ¬ MeasureTheory.IntegrableOn (integrand Y L) (Set.Ioo (0:ℝ) 1) := by
  intro Y L
  have hnorm : ∀ t : ℝ, 0 < t → ‖integrand Y L t‖ = t ^ (-2 : ℝ) := fun t ht => by
    unfold integrand
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_div, norm_one, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg ht.le]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast, one_div]
  refine ⟨hnorm, ?_⟩
  intro hint
  have hint_norm : MeasureTheory.IntegrableOn (fun t : ℝ => ‖integrand Y L t‖) (Set.Ioo (0 : ℝ) 1) :=
    hint.norm
  have hint_rpow : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    refine hint_norm.congr_fun (fun t ht => hnorm t ht.1) measurableSet_Ioo
  have hnot := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := (-2 : ℝ)) (t := 1) zero_lt_one).mp hint_rpow
  norm_num at hnot

end OMA.P_mo_255393

theorem OMA.solution : type_of% @OMA.S_mo_255393.main := OMA.P_mo_255393.solution
