import OMAStatements.S_oeis_a400823

/-! Analyze initial indices separately and simplify shifted factorial or recurrence terms in the remaining identity.
Based on the earlier proof in the Left to Solve repository. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a400823.main := by
  intro n h
  rw [← Nat.sub_add_cancel h]
  rfl
