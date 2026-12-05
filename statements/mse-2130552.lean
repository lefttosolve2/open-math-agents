import Mathlib

/-!
# {x,y} = {u,v} implies (x=u and y=v) or (x=v and y=u)

The question asks for a proof that if `{x,y} = {u,v}` then `(x = u ∧ y = v) ∨ (x = v ∧ y = u)`.
Formalized here: for sets `{x, y}` and `{u, v}` built from elements of a type `α`, `({x, y} : Set α) = {u, v}` implies the disjunction.

Source: https://math.stackexchange.com/questions/2130552
-/

namespace OMA.S_mse_2130552

theorem main : ∀ (α : Type) (x y u v : α), ({x, y} : Set α) = {u, v} → (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  sorry

end OMA.S_mse_2130552
