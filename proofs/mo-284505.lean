import OMAStatements.S_mo_284505

namespace OMA.P_mo_284505
open OMA.S_mo_284505 MeasureTheory Set

theorem solution :
    Measure.dirac (0 : ℝ) (Icc 0 1) = 1 ∧
    Measure.dirac (0 : ℝ) (Ioo 0 1) = 0 ∧
    (∫ x, (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x ∂(Measure.dirac 0)) = 1 ∧
    (∫ x, (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x ∂(Measure.dirac 0)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Measure.dirac_apply' 0 measurableSet_Icc]
    simp [Set.indicator_of_mem (show (0 : ℝ) ∈ Icc 0 1 by norm_num)]
  · rw [Measure.dirac_apply' 0 measurableSet_Ioo]
    simp [Set.indicator_of_notMem (show (0 : ℝ) ∉ Ioo 0 1 by norm_num)]
  · rw [integral_dirac' _ 0 (StronglyMeasurable.indicator stronglyMeasurable_const measurableSet_Icc)]
    simp [Set.indicator_of_mem (show (0 : ℝ) ∈ Icc 0 1 by norm_num)]
  · rw [integral_dirac' _ 0 (StronglyMeasurable.indicator stronglyMeasurable_const measurableSet_Ioo)]
    simp [Set.indicator_of_notMem (show (0 : ℝ) ∉ Ioo 0 1 by norm_num)]

end OMA.P_mo_284505

theorem OMA.solution : type_of% @OMA.S_mo_284505.main := OMA.P_mo_284505.solution
