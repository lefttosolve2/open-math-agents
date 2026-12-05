import Mathlib

/-!
# 7 + 7^2 + ... + 7^(4n) is a multiple of 100

The question asks to prove that `7 + 7² + 7³ + ⋯ + 7^{4n} = 100a` for some whole number `a`.
Formalized here: `100` divides `∑_{k=1}^{4n} 7^k` for every natural `n`.

Source: https://math.stackexchange.com/questions/2611490
-/

namespace OMA.S_mse_2611490

theorem main : ∀ n : ℕ, 100 ∣ ∑ k ∈ Finset.Icc 1 (4 * n), 7 ^ k := by
  sorry

end OMA.S_mse_2611490
