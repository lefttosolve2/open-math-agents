import Mathlib

namespace OMA.S_mo_263751

/-- Pigeonhole Principle: if `f : α → β` is a function between finite types with
`card β < card α`, then there exist distinct `x, y : α` such that `f x = f y`. -/
theorem main :
    ∀ {α β : Type} [Fintype α] [Fintype β] (f : α → β),
      Fintype.card β < Fintype.card α → ∃ x y, x ≠ y ∧ f x = f y := by
  sorry

end OMA.S_mo_263751
