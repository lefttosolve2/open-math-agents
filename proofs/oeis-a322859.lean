import OMAStatements.S_oeis_a322859
import Mathlib

/-!
# A322859: the claimed bounds fail at `n = 1`

`a(0) = 1` (the empty permutation) and `a(1) = 1` (the single permutation `[0]`, whose label list
`[0]` has no repetitions). The second claim at `n = 1` asks for
`(1 - 2) · a(0) ≤ a(1) ≤ (1 - 1) · a(0)`, i.e. `a(1) ≤ 0`, which is false.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a322859.main) := by
  rintro ⟨-, hbounds, -⟩
  -- the bounds at n = 1 would force a(1) ≤ 0, but a(1) = 1 by evaluation
  have h1 := hbounds 1 le_rfl
  revert h1
  decide
