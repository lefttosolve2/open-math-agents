import OMAStatements.S_mo_81842

namespace OMA.P_mo_81842

open MeasureTheory

theorem solution : type_of% @OMA.S_mo_81842.main := by
  intro Ω _ μ t a w ht hae hw hexp
  constructor
  · rw [← integral_const_mul]
    refine integral_mono_ae (hw.const_mul (Real.exp (-t))) hexp ?_
    filter_upwards [hae] with x ⟨_, hat, hw0⟩
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hw0
  · refine integral_mono_ae hexp hw ?_
    filter_upwards [hae] with x ⟨ha0, _, hw0⟩
    have hle1 : Real.exp (-a x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith

end OMA.P_mo_81842

theorem OMA.solution : type_of% @OMA.S_mo_81842.main :=
  OMA.P_mo_81842.solution
