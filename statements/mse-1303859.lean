import Mathlib

/-!
# If the decimal expansion of a/b contains the block 7143, then b > 1250

The question (Bundeswettbewerb Mathematik 2015): if the decimal expansion of `a/b` (`a, b` natural, `b > 0`) contains the block `7143` after the decimal point, show `b > 1250`. Reading: the block occupies decimal places `k − 3, …, k` for some `k ≥ 4`, i.e. `⌊10ᵏ a / b⌋ mod 10⁴ = 7143`. Then the fractional part `c/b` of `10ᵏ⁻⁴ a / b` lies in `[0.7143, 0.7144)`, so `0 < 7c − 5b` and `7c/b − 5 < 0.0008`, giving `b > 1250`.

Source: https://math.stackexchange.com/questions/1303859
-/

namespace OMA.S_mse_1303859

theorem main : ∀ a b k : ℕ, 0 < b → 4 ≤ k → 10 ^ k * a / b % 10000 = 7143 → 1250 < b := by
  sorry

end OMA.S_mse_1303859
