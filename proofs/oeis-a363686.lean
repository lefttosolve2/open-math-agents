import OMAStatements.S_oeis_a363686

open OMA.S_oeis_a363686

theorem OMA.solution : type_of% @OMA.S_oeis_a363686.main := by
  intro n _ _
  refine ⟨1, by decide, ?_⟩
  have he : 2 ^ binaryCost (1 / 2) = 1 := by decide
  rw [he]
  simp only [Nat.ModEq, Nat.mod_one]
