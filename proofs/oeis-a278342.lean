import OMAStatements.S_oeis_a278342

/-!
# Proof of oeis-a278342

Each value `a n` for `n < 56` is the `n`-th entry of the explicit 56-element list,
so bounded universal quantification up to `56` is verified directly by `decide`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a278342.main := by
  decide
