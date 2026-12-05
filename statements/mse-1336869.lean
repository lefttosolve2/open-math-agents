import Mathlib

/-!
# Modulo a prime p > 3 some nonzero residue is not its own inverse

The question: is it true that for every prime `p > 2` some element modulo `p` has an inverse different from itself? The claim fails at `p = 3`, where `1` and `2` are both their own inverses, so the hypothesis here is `p > 3`. Then `2` works, because `2 · 2 = 1` would force `p ∣ 3`.

Source: https://math.stackexchange.com/questions/1336869
-/

namespace OMA.S_mse_1336869

theorem main : ∀ p : ℕ, p.Prime → 3 < p → ∃ x : ZMod p, x ≠ 0 ∧ x⁻¹ ≠ x := by
  sorry

end OMA.S_mse_1336869
