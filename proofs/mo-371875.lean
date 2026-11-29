import OMAStatements.S_mo_371875
import Mathlib

/-!
# MO 371875: commuting with `a`

`a (b (c x)) = b (a (c x)) = b (c (a x))`, using `b ∘ a = a ∘ b` and then `a ∘ c = c ∘ a`.
-/

namespace OMA.P371875

theorem main' : ∀ (X : Type) (a b c : X → X),
    b ∘ a = a ∘ b → a ∘ c = c ∘ a →
    a ∘ b ∘ c = b ∘ c ∘ a := by
  intro X a b c h1 h2
  funext x
  have e2 : a (c x) = c (a x) := congrFun h2 x
  have e1 : b (a (c x)) = a (b (c x)) := congrFun h1 (c x)
  show a (b (c x)) = b (c (a x))
  rw [← e2]
  exact e1.symm

end OMA.P371875

theorem OMA.solution : type_of% @OMA.S_mo_371875.main := OMA.P371875.main'
