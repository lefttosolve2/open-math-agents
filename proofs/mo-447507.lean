import OMAStatements.S_mo_447507
import Mathlib

/-!
# Root counts for a quadratic equation over F₇ (MathOverflow 447507)

Certifies the exact root counts in `ZMod 7` for `(1 - x) ^ 2 = u * x` across all
`u ≠ 0` in `ZMod 7` by finite case splitting (`fin_cases u`) and kernel `decide`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_447507.main := by
  decide
