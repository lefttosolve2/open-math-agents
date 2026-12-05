import Mathlib

/-!
# An integer Cauchy sequence is eventually constant

The question: let `(xₙ)` be a Cauchy sequence of integers; prove that it is eventually constant. Cauchy is taken in `ℝ`. With `ε = 1/2` there is `N` with `|xₙ − x_N| < 1/2` for `n ≥ N`, and distinct integers differ by at least `1`.

Source: https://math.stackexchange.com/questions/1053700
-/

namespace OMA.S_mse_1053700

theorem main : ∀ x : ℕ → ℤ, CauchySeq (fun n => (x n : ℝ)) → ∃ N, ∀ n ≥ N, x n = x N := by
  sorry

end OMA.S_mse_1053700
