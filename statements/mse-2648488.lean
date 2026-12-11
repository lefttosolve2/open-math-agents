import Mathlib

/-!
# inf {(m − n)/(m + n) : m, n ≥ 1} = −1

The question: for `T = {(m − n)/(m + n) : m, n ∈ ℕ}` with `ℕ` starting at `1`, use the Archimedean property to prove `inf T = −1`. Every element is `≥ −1` since `m > 0`; and for `w > −1`, taking `m = 1` and `n` large gives `(1 − n)/(1 + n) = −1 + 2/(1 + n) < w`.

Source: https://math.stackexchange.com/questions/2648488
-/

namespace OMA.S_mse_2648488

theorem main : sInf {t : ℝ | ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ t = ((m : ℝ) - n) / ((m : ℝ) + n)} = -1 := by
  sorry

end OMA.S_mse_2648488
