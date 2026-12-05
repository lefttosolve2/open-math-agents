import OMAStatements.S_mo_376132

theorem OMA.solution : type_of% @OMA.S_mo_376132.main := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · simp [HasCompactSupport]
  · simp
  · simp
  · simp
  · intro x hx; constructor <;> linarith [hx.1, hx.2]
  · intro h
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
    rw [h] at h0
    simpa using h0