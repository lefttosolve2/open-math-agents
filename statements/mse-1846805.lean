import Mathlib

/-!
# (x² − 2)(x² − 3)(x² − 6) has a root in 𝔽ₚ for every prime p

The question: for a prime `p`, show `f = (x² − 2)(x² − 3)(x² − 6)` has a root in `𝔽ₚ`. If `2` or `3` is a square there is a root; otherwise the quadratic character gives `χ(2) = χ(3) = −1`, so `χ(6) = χ(2)χ(3) = 1` and `6` is a square (or `6 = 0`, also a square).

Source: https://math.stackexchange.com/questions/1846805
-/

namespace OMA.S_mse_1846805

theorem main : ∀ (p : ℕ) [Fact p.Prime], ∃ x : ZMod p, (x ^ 2 - 2) * (x ^ 2 - 3) * (x ^ 2 - 6) = 0 := by
  sorry

end OMA.S_mse_1846805
