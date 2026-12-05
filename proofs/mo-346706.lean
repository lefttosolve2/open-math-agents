import OMAStatements.S_mo_346706
import Mathlib

/-!
Multiplying the goal by v, it becomes a linear combination of the four relations; then cancel v ≠ 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_346706.main := by
  intro v e f c d p q r hv h1 h2 h3 h4
  have key : v * (2*p*r) = v * (d*(p*r-q*r+2*q)) := by
    linear_combination 2*p*r*h1 - (p*r-q*r+2*q)*h2 + (4-2*r)*h3 + 2*p*h4
  exact mul_left_cancel₀ hv.ne' key
