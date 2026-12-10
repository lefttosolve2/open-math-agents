import Mathlib

namespace OMA.S_mo_54018

/-- Wilson's Theorem: for every prime `p`, `(p - 1)! ≡ -1 (mod p)`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime], ((p - 1).factorial : ZMod p) = -1 := by
  sorry

end OMA.S_mo_54018
