import Mathlib

/-!
# If a ≡ b (mod kn) then aᵏ ≡ bᵏ (mod k²n)

The question asks how to prove that if `a ≡ b (mod kn)` then `aᵏ ≡ bᵏ (mod k²n)`.
Formalized here for integers `a`, `b` and natural `k`, `n`.

Source: https://math.stackexchange.com/questions/87383
-/

namespace OMA.S_mse_87383

theorem main : ∀ (a b : ℤ) (k n : ℕ), a ≡ b [ZMOD (k : ℤ) * n] → a ^ k ≡ b ^ k [ZMOD (k : ℤ) ^ 2 * n] := by
  sorry

end OMA.S_mse_87383
