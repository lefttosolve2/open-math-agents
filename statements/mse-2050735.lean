import Mathlib

/-!
# 5^(2^(m-3)) ≡ 1 + 2^(m-1) (mod 2^m) for m ≥ 3

The question asks to prove that `5^(2^(m-3)) ≡ 1 + 2^(m-1) (mod 2^m)`. Formalized for `m ≥ 3`, where the exponents are natural numbers; computed in `ℤ`.

Source: https://math.stackexchange.com/questions/2050735
-/

namespace OMA.S_mse_2050735

theorem main : ∀ m : ℕ, 3 ≤ m → (5 : ℤ) ^ (2 ^ (m - 3)) ≡ 1 + 2 ^ (m - 1) [ZMOD 2 ^ m] := by
  sorry

end OMA.S_mse_2050735
