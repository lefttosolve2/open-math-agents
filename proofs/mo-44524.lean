import OMAStatements.S_mo_44524
open OMA.S_mo_44524
theorem a : IsTiling 6 5 [(0, 0, 3), (3, 0, 3), (0, 3, 2), (2, 3, 2), (4, 3, 2)] := by
  unfold IsTiling
  decide
theorem b : euclidCount 6 5 = 6 := by
  simp [euclidCount]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_44524.main) := by
  intro h
  have c := h 6 5 (by norm_num) (by norm_num)
  rw [b] at c
  have d : minSquares 6 5 ≤ 5 := Nat.sInf_le ⟨_, a, rfl⟩
  omega
