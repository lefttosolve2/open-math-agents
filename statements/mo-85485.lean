import Mathlib

namespace OMA.S_mo_85485

/-- Knaster–Tarski Fixed Point Theorem: every order-preserving self-map on a complete lattice
has a least fixed point. -/
theorem main :
    ∀ {α : Type} [CompleteLattice α] (f : α →o α),
      ∃ x : α, f x = x ∧ ∀ y : α, f y = y → x ≤ y := by
  sorry

end OMA.S_mo_85485
