import Mathlib

/-!
# At most n solutions of x^n = 1 modulo p

The question asks to show that in `ℤ_p` (`p` prime) there are at most `n` solutions of `xⁿ = 1`.
Formalized here: for a prime `p` and `n > 0`, the set of `x : ZMod p` with `x ^ n = 1` has at most `n` elements.

Source: https://math.stackexchange.com/questions/2510382
-/

namespace OMA.S_mse_2510382

theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 0 < n → (Finset.univ.filter (fun x : ZMod p => x ^ n = 1)).card ≤ n := by
  sorry

end OMA.S_mse_2510382
