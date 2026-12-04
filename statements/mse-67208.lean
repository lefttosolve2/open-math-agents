import Mathlib

/-!
# If n > 1 divides (n-1)! then n is composite

The question asks to prove that if a natural number `n` divides `(n − 1)!` then `n` is composite.
Formalized here for `n > 1` (for `n = 1`, which divides `0! = 1`, "composite" does not apply), with composite read as "not prime".

Source: https://math.stackexchange.com/questions/67208
-/

namespace OMA.S_mse_67208

theorem main : ∀ n : ℕ, 1 < n → n ∣ (n - 1).factorial → ¬ n.Prime := by
  sorry

end OMA.S_mse_67208
