import Mathlib

/-!
# ⌊n/2⌋ + ⌈n/2⌉ = n for every integer n

The question: prove that `⌊n/2⌋ + ⌈n/2⌉ = n` for every integer `n`. Split on parity: for `n = 2k` both terms are `k`; for `n = 2k + 1` they are `k` and `k + 1`.

Source: https://math.stackexchange.com/questions/878854
-/

namespace OMA.S_mse_878854

theorem main : ∀ n : ℤ, ⌊(n : ℝ) / 2⌋ + ⌈(n : ℝ) / 2⌉ = n := by
  sorry

end OMA.S_mse_878854
