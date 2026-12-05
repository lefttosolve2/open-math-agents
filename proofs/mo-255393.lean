import OMAStatements.S_mo_255393
open OMA.S_mo_255393
namespace OMAAux_S_mo_255393

theorem main_aux : ∀ Y L : ℝ,
  (∀ t : ℝ, 0 < t → ‖integrand Y L t‖ = t^(-2:ℝ)) ∧
  ¬ MeasureTheory.IntegrableOn (integrand Y L) (Set.Ioo (0:ℝ) 1)  := by
  intro Y L
  have hn : ∀ t : ℝ, 0 < t → ‖integrand Y L t‖ = t^(-2:ℝ) := by
    intro t ht
    unfold integrand
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, norm_one,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le, Real.rpow_neg ht.le, one_div,
      Real.rpow_two]
  refine ⟨hn, fun h => ?_⟩
  have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => t^(-2:ℝ)) (Set.Ioo (0:ℝ) 1) := by
    refine MeasureTheory.IntegrableOn.congr_fun h.norm (fun t ht => ?_) measurableSet_Ioo
    exact hn t ht.1
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at h2
  norm_num at h2
end OMAAux_S_mo_255393

theorem OMA.solution : type_of% @OMA.S_mo_255393.main := by exact @OMAAux_S_mo_255393.main_aux
