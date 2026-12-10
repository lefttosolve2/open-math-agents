import Mathlib

namespace OMA.S_mo_425047

/-- Wilson's Theorem: for every prime `p`, `(p - 1)! ≡ -1` in `ZMod p`. -/
theorem main :
    ∀ (p : ℕ) [Fact (Nat.Prime p)], ((p - 1).factorial : ZMod p) = -1 := by
  sorry

end OMA.S_mo_425047
