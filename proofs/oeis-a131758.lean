import OMAStatements.S_oeis_a131758

/-!
# Disproof of A131758

We disprove the conjecture in `OMA.S_oeis_a131758.main` by exhibiting a counterexample at `n = 3`.
For `n = 3`, the row of coefficients is `[4, -14, 10, 6]`, whose greatest common divisor is
`rowContent = 2`, whereas `D 3 = 1` (since `1` is the only divisor `d` of `3` with `d * d ≤ 3`).
-/

open OMA.S_oeis_a131758 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131758.main) := by
  intro h
  let row : Fin 4 → ℤ := ![4, -14, 10, 6]
  have hrow : IsSourceRow 3 row := by
    intro m
    fin_cases m <;>
      norm_num [row, a, Finset.sum_range_succ, Nat.choose, Nat.factorial]
  have h3 := h.2 3 (by omega) row hrow
  have hcontent : rowContent row = 2 := by
    decide
  have hD : D 3 = 1 := by
    decide
  omega
