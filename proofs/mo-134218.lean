import OMAStatements.S_mo_134218

namespace OMA.P_mo_134218

theorem solution : type_of% @OMA.S_mo_134218.main := by
  refine ⟨fun x => ?_, continuous_abs, ?_⟩
  · rw [abs_abs]
    have h1 : (1 : ℝ) ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
    nlinarith [abs_nonneg x]
  · exact not_differentiableAt_abs_zero

end OMA.P_mo_134218

theorem OMA.solution : type_of% @OMA.S_mo_134218.main :=
  OMA.P_mo_134218.solution
