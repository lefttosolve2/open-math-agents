import Mathlib

/-!
# Upper triangular [[a, b], [0, c]] and [[d, e], [0, f]] commute iff det [[b, a − c], [e, d − f]] = 0

The question: show that `A = [[a, b], [0, c]]` and `B = [[d, e], [0, f]]` commute if and only if `det [[b, a − c], [e, d − f]] = 0`. Stated over `ℝ`. `AB` and `BA` agree except possibly in the `(0, 1)` entry, where `AB` has `ae + bf` and `BA` has `db + ec`; their difference is `−(b(d − f) − (a − c)e)`, the negated determinant.

Source: https://math.stackexchange.com/questions/1261560
-/

namespace OMA.S_mse_1261560

theorem main : ∀ a b c d e f : ℝ, (!![a, b; 0, c]) * (!![d, e; 0, f]) = (!![d, e; 0, f]) * (!![a, b; 0, c]) ↔ Matrix.det (!![b, a - c; e, d - f]) = 0 := by
  sorry

end OMA.S_mse_1261560
