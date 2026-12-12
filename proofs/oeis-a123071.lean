import OMAStatements.S_oeis_a123071

open OMA.S_oeis_a123071 in
theorem OMA.solution : type_of% @OMA.S_oeis_a123071.main := fun n _ => by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m <;>
    simp [a, b, add_assoc, Nat.mul_add_div two_pos] <;> ring
