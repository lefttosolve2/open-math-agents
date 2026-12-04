import OMAStatements.S_mo_437250
import Mathlib

-- With A = w1^(q^n), B = w2^(q^n), C = w1^(q^m), D = w2^(q^m):
-- b1 * (A*D - C*B) = D*(b1*A + b2*B) - B*(b1*C + b2*D) = 0, and b1 is nonzero.

theorem OMA.solution : type_of% @OMA.S_mo_437250.main := by
  intro K _ q n m b₁ b₂ w₁ w₂ hb h1 h2
  have h : b₁ * (w₁ ^ (q ^ n) * w₂ ^ (q ^ m) - w₁ ^ (q ^ m) * w₂ ^ (q ^ n)) = 0 := by
    linear_combination w₂ ^ (q ^ m) * h1 - w₂ ^ (q ^ n) * h2
  rcases mul_eq_zero.mp h with h3 | h3
  · exact absurd h3 hb
  · exact sub_eq_zero.mp h3
