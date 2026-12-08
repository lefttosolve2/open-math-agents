import Mathlib

/-!
# 1! + 2! + ⋯ + 1000! leaves remainder 9 on division by 12

The question: find the remainder when `1! + 2! + 3! + ⋯ + 1000!` is divided by `12`. It is `9`: `1! + 2! + 3! = 9`, and `12` divides `4! = 24`, hence every `k!` with `k ≥ 4`.

Source: https://math.stackexchange.com/questions/618992
-/

namespace OMA.S_mse_618992

theorem main : (∑ k ∈ Finset.Icc 1 1000, Nat.factorial k) % 12 = 9 := by
  sorry

end OMA.S_mse_618992
