import OMAStatements.S_oeis_a400823

open OMA.S_oeis_a400823

theorem OMA.solution : type_of% @OMA.S_oeis_a400823.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [show 6 + k = k + 6 by omega, a]
  congr 1