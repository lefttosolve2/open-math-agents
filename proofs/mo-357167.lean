import OMAStatements.S_mo_357167
import Mathlib

/-!
With `D x = d x + A x` one computes
`D (D x) = d (d x) + d (A x) + A (d x) + A (A x) = (d A) x - A (d x) + A (d x) + A A x`,
which is `(d A + A A) x`. Taking `x = 1` shows that `D ∘ D = 0` forces `d A + A A = 0`;
the converse is immediate from the formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_357167.main := by
  intro R _ d A h1 h2
  have key : ∀ x : R, d (d x + A * x) + A * (d x + A * x) = (d A + A * A) * x := by
    intro x
    rw [map_add, h1, h2, mul_add, add_mul, zero_add, mul_assoc A A x]
    abel
  intro D
  constructor
  · exact key
  · constructor
    · intro h
      exact (mul_one _).symm.trans ((key 1).symm.trans (h 1))
    · intro h x
      exact (key x).trans (by rw [h, zero_mul])
