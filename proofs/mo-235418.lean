import OMAStatements.S_mo_235418
import Mathlib

-- Algebraicity is transitive in towers of domains: an element of R3 algebraic over R2 is
-- algebraic over R1 once R2 is algebraic over R1 (restriction of scalars, Mathlib).
theorem OMA.solution : type_of% @OMA.S_mo_235418.main := by
  intro R1 R2 R3 _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact Algebra.IsAlgebraic.trans R1 R2 R3
