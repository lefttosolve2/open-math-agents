import OMAStatements.S_oeis_a338041

/-!
# Proof of OEIS A338041

Proves `OMA.S_oeis_a338041.main`, showing that `OMA.S_oeis_a338041.a n` equals
`(n ^ 2 + 8 * n - 5) / 4` for odd `n` and `(n ^ 2 + 2 * n) / 4` for even `n`,
which holds definitionally.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a338041.main := by
  intro n _
  rfl
