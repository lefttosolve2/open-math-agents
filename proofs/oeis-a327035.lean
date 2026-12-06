import OMAStatements.S_oeis_a327035

/-! `a` is valued in `ℕ`, so `0 ≤ a n` holds for every `n`. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a327035.main := fun n => Nat.zero_le (OMA.S_oeis_a327035.a n)
