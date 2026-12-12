import Mathlib

/-!
# 0 is not an isolated point of {0} ∪ {1, 1/2, 1/3, …}

The question: in `S = {0} ∪ {1, 1/2, 1/3, …} ⊆ ℝ`, prove that `0` is not isolated. Stated as: every open ball about `0` of radius `ε > 0` contains a point of `S` other than `0`. By the Archimedean property there is `n` with `1/(n+1) < ε`.

Source: https://math.stackexchange.com/questions/1414622
-/

namespace OMA.S_mse_1414622

theorem main : ∀ ε : ℝ, 0 < ε → ∃ x ∈ ({0} ∪ Set.range (fun n : ℕ => 1 / ((n : ℝ) + 1)) : Set ℝ), x ≠ 0 ∧ |x - 0| < ε := by
  sorry

end OMA.S_mse_1414622
