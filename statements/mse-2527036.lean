import Mathlib

/-!
# inf{1/n : n ∈ ℕ} = 0

The question: prove rigorously that `inf{1/n : n ∈ ℕ} = 0`, with `ℕ = {1, 2, …}`. Every `1/n` is positive, and by the Archimedean property every `w > 0` exceeds some `1/(n + 1)`.

Source: https://math.stackexchange.com/questions/2527036
-/

namespace OMA.S_mse_2527036

theorem main : sInf {x : ℝ | ∃ n : ℕ, 0 < n ∧ x = 1 / n} = 0 := by
  sorry

end OMA.S_mse_2527036
