import OMAStatements.S_mo_425189
import Mathlib

/-!
Distribute the square over the division, combine the two fractions over n², and use
cos² + sin² = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_425189.main := by
  intro n _ t
  rw [div_pow, div_pow, ← add_div, Real.cos_sq_add_sin_sq]
