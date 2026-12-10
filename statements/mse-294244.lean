import Mathlib

/-!
# The relation y = 2x - 1 from C to D

The question defines `C = {x ∈ ℤ : 0 < x < 10}`, `D = {y ∈ ℤ : 1 < y < 9}` and a relation `S` from `C` to `D` with `(x,y) ∈ S` iff `y = 2x - 1`, and asks to list the ordered pairs of `S`.
Formalized here: the set of integer pairs `(x,y)` with `0 < x < 10`, `1 < y < 9`, `y = 2x - 1` is `{(2,3), (3,5), (4,7)}`.

Source: https://math.stackexchange.com/questions/294244
-/

namespace OMA.S_mse_294244

theorem main : {p : ℤ × ℤ | 0 < p.1 ∧ p.1 < 10 ∧ 1 < p.2 ∧ p.2 < 9 ∧ p.2 = 2 * p.1 - 1} = ({(2, 3), (3, 5), (4, 7)} : Set (ℤ × ℤ)) := by
  sorry

end OMA.S_mse_294244
