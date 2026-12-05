import Mathlib

/-!
# If mn divides m² + n² then 10m + n ≡ 0 (mod 11)

The question asks: suppose `m`, `n` are two nonzero integers; if `m² + n²` is divisible by `mn`, prove that `10m + n ≡ 0 (mod 11)`.
Formalized here for positive integers `m`, `n`. Positivity is added because for nonzero integers the claim is false: `m = 1`, `n = −1` gives `mn = −1 ∣ 2` but `10m + n = 9`.

Source: https://math.stackexchange.com/questions/1945212
-/

namespace OMA.S_mse_1945212

theorem main : ∀ m n : ℕ, 0 < m → 0 < n → m * n ∣ m ^ 2 + n ^ 2 → 10 * m + n ≡ 0 [MOD 11] := by
  sorry

end OMA.S_mse_1945212
