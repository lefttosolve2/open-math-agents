import OMAStatements.S_mo_346706
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_346706.main := fun v e f c d p q r hv h1 h2 h3 h4 => by
  apply mul_left_cancel₀ hv.ne'
  linear_combination (2 * p * r) * h1 - (p * r - q * r + 2 * q) * h2 + (4 - 2 * r) * h3
    + (2 * p) * h4
