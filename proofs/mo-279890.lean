import OMAStatements.S_mo_279890

theorem OMA.solution : type_of% @OMA.S_mo_279890.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k n
    rw [Nat.pred_iterate]
    omega
  · intro k x n hx
    rw [Nat.pred_iterate]
    omega
  · intro k
    exact Nat.card_Iic k
