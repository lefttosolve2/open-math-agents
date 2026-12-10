import Mathlib

namespace OMA.S_mo_128587

/-- Krull's Maximal Ideal Theorem: every proper ideal `I` of a ring `R` is contained in a
maximal ideal `M`. -/
theorem main :
    ∀ {R : Type} [Ring R] (I : Ideal R), I ≠ ⊤ → ∃ M : Ideal R, M.IsMaximal ∧ I ≤ M := by
  sorry

end OMA.S_mo_128587
