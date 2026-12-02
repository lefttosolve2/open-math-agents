import Mathlib

/-!
# A purely reflexive relation is transitive

The question asks whether a relation consisting only of the reflexive pairs `(a,a), (b,b), (c,c), (d,d)` on a set is automatically transitive.
Formalized here: for any relation `R` on a type `α` such that `R x y` implies `x = y`, `R` is transitive.

Source: https://math.stackexchange.com/questions/2650004
-/

namespace OMA.S_mse_2650004

theorem main : ∀ (α : Type) (R : α → α → Prop), (∀ x y, R x y → x = y) → Transitive R := by
  sorry

end OMA.S_mse_2650004
