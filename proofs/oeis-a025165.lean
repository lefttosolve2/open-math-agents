import OMAStatements.S_oeis_a025165

open OMA.S_oeis_a025165 in
-- split by parity, unfold the Hermite recurrence down to H(2m), H(2m+1), then ring
theorem OMA.solution : type_of% @OMA.S_oeis_a025165.main := by
  intro n _
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = m*2+5 ∨ n = m*2+6 := ⟨(n-5)/2, by omega⟩ <;>
  simp [a, hermiteOne, Nat.add_div] <;> ring
