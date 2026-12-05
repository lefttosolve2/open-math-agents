import OMAStatements.S_mo_208168

theorem OMA.solution : type_of% @OMA.S_mo_208168.main := by
  intro n L h hh
  classical
  refine ⟨fun q y => if q = 0 then y else 0, fun _ p => h p, ?_, fun _ p => hh p, ?_⟩
  · intro q
    by_cases hq : q = 0
    · simp only [if_pos hq]; exact LipschitzWith.id
    · simpa [hq] using (LipschitzWith.const (0:ℝ)).weaken (show (0:NNReal) ≤ 1 by norm_num)
  · intro x
    simp
