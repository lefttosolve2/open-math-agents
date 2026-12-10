import Mathlib

namespace OMA.S_mo_482576

/-- Zorn's Lemma: if every chain in a preorder `α` is bounded above, then `α` has a maximal
element. -/
theorem main :
    ∀ {α : Type} [Preorder α],
      (∀ c : Set α, IsChain (· ≤ ·) c → BddAbove c) → ∃ m : α, IsMax m := by
  sorry

end OMA.S_mo_482576
