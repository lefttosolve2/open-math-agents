import Mathlib

namespace OMA.S_mo_235929

/-- Fermat's Little Theorem: for every prime `p` and every `a ∈ ZMod p`, `a ^ p = a`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (a : ZMod p), a ^ p = a := by
  sorry

end OMA.S_mo_235929
