import OMAStatements.S_oeis_a026008

-- Shorter proof. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a026008.lean (via LTS Wiki)
open OMA.S_oeis_a026008
theorem OMA.solution : type_of% @OMA.S_oeis_a026008.main := by
  intro t
  obtain ⟨k, rfl|rfl⟩ := Nat.even_or_odd' t <;>
    simp [a, evenTerm, oddTerm, Nat.mul_add_div, Nat.factorial_succ, mul_add, add_assoc] <;>
    field_simp <;> ring
