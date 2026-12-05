import Mathlib

/-!
# m! n! < (m+n)! for positive integers

The question asks to prove `m! n! < (m+n)!` for positive integers `m, n`.
Formalized here for natural numbers `m n ≥ 1`.

Source: https://math.stackexchange.com/questions/155599
-/

namespace OMA.S_mse_155599

theorem main : ∀ m n : ℕ, 0 < m → 0 < n → m.factorial * n.factorial < (m + n).factorial := by
  sorry

end OMA.S_mse_155599
