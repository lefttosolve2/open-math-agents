import Mathlib

/-!
# p odd prime, x² ≡ 1 (mod pᵃ) ⟹ x ≡ ±1 (mod pᵃ)

The question: let `a` be a positive integer and `p` an odd prime. Show that if `x² ≡ 1 (mod pᵃ)`, then `x ≡ ±1 (mod pᵃ)`. (The statement also holds for `a = 0`, so no positivity hypothesis on `a` is needed.)

Source: https://math.stackexchange.com/questions/2636549
-/

namespace OMA.S_mse_2636549

theorem main : ∀ p a : ℕ, p.Prime → p ≠ 2 → ∀ x : ℤ, x ^ 2 ≡ 1 [ZMOD (p : ℤ) ^ a] → x ≡ 1 [ZMOD (p : ℤ) ^ a] ∨ x ≡ -1 [ZMOD (p : ℤ) ^ a] := by
  sorry

end OMA.S_mse_2636549
