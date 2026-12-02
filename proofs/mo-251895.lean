import OMAStatements.S_mo_251895

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_251895.main := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    exact zero_ne_one this
  · intro x
    exact ⟨deriv_const x (0 : ℝ), deriv_const x (1 : ℝ)⟩
  · intro v
    simp [deriv_const]
