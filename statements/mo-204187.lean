import Mathlib

namespace OMA.S_mo_204187

/-- Cantor's Theorem: there is no surjection from any type `α` to its power set `Set α`. -/
theorem main :
    ∀ {α : Type} (f : α → Set α), ¬ Function.Surjective f := by
  sorry

end OMA.S_mo_204187
