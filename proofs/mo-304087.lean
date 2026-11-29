import OMAStatements.S_mo_304087
import Mathlib

/-!
For each `n ≤ 5`, substitute `y = -1 - x`. Both sides are then explicit polynomials in `x` and `z`,
so the identity is checked by `ring` after expanding the generalized binomial coefficients.
-/

open OMA.S_mo_304087 in
theorem OMA.solution : type_of% @OMA.S_mo_304087.main := by
  intro n hn x y z hxy
  obtain rfl : y = -1 - x := by linarith
  interval_cases n <;>
    simp [gbinom, Finset.sum_range_succ, descPochhammer_succ_right, Nat.factorial] <;> ring
