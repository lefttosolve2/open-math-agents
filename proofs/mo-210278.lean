import OMAStatements.S_mo_210278
import Mathlib

/-!
# Proof of MO 210278: Integral points in a bounded box on `2y² = x⁶ - x² + 2`

Verifies the cardinality of solutions in `[-3, 3] × [-19, 19]` (273 points) by kernel `decide`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_210278.main := by
  decide
