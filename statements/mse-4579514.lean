import Mathlib

/-!
# a^n - b^n = (a - b) times the sum of a^k b^(n-1-k)

The question asks to verify the proof of `aⁿ − bⁿ = (a − b) ∑_{k=0}^{n-1} aᵏ bⁿ⁻¹⁻ᵏ`.
Formalized here: in a commutative ring, `a ^ n - b ^ n = (a - b) * ∑_{k<n} a ^ k * b ^ (n - 1 - k)`.

Source: https://math.stackexchange.com/questions/4579514
-/

namespace OMA.S_mse_4579514

theorem main : ∀ (R : Type) [CommRing R] (a b : R) (n : ℕ), a ^ n - b ^ n = (a - b) * ∑ k ∈ Finset.range n, a ^ k * b ^ (n - 1 - k) := by
  sorry

end OMA.S_mse_4579514
