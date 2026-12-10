import Mathlib

namespace OMA.S_mo_42485

/-- Knaster–Tarski Fixed Point Theorem: every monotone self-map on a complete lattice
has a fixed point. -/
theorem main :
    ∀ {α : Type} [CompleteLattice α] (f : α →o α), ∃ x : α, f x = x := by
  sorry

end OMA.S_mo_42485
