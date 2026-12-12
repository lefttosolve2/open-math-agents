import Mathlib

/-!
# If p and 8p - 1 are prime then 8p + 1 is composite

The question asks to prove that if `p` and `8p - 1` are prime numbers then `8p + 1` is composite.
Formalized here as: `8p + 1` is not prime (it is larger than `1`).

Source: https://math.stackexchange.com/questions/2125958
-/

namespace OMA.S_mse_2125958

theorem main : ∀ p : ℕ, p.Prime → (8 * p - 1).Prime → ¬ (8 * p + 1).Prime := by
  sorry

end OMA.S_mse_2125958
