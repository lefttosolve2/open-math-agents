import Mathlib

/-!
# If sₙ/n → L ≠ 0, then (sₙ) is not bounded

The question: if `lim sₙ/n = L ≠ 0`, then `(sₙ)` is not bounded. Sequences are indexed from `0` (with `sₙ/0 = 0`, which does not affect the limit). If `|sₙ| ≤ M` for all `n`, then `|sₙ/n| ≤ M/n → 0`, so `L = 0` by uniqueness of limits.

Source: https://math.stackexchange.com/questions/4736097
-/

namespace OMA.S_mse_4736097

theorem main : ∀ (s : ℕ → ℝ) (L : ℝ), L ≠ 0 → Filter.Tendsto (fun n : ℕ => s n / n) Filter.atTop (nhds L) → ¬ ∃ M : ℝ, ∀ n, |s n| ≤ M := by
  sorry

end OMA.S_mse_4736097
