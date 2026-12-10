import Mathlib

namespace OMA.S_mo_253304

/-- Cantor's Theorem: for any type `α`, there is no surjection from `α` onto its power set `Set α`. -/
theorem main :
    ∀ (α : Type) (f : α → Set α), ¬ Function.Surjective f := by
  sorry

end OMA.S_mo_253304
