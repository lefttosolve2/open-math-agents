import Mathlib

/-!
# c^(1/n) is increasing for 0 < c < 1

The question asks to show that the sequence `x_n = c^{1/n}` is increasing for `0 < c < 1`.
Formalized here for real `c` with the sequence indexed from `n = 1` (so the term at index `n` is `c^{1/(n+1)}`), as strict monotonicity.

Source: https://math.stackexchange.com/questions/1493274
-/

namespace OMA.S_mse_1493274

theorem main : ∀ c : ℝ, 0 < c → c < 1 → StrictMono (fun n : ℕ => c ^ (1 / ((n : ℝ) + 1))) := by
  sorry

end OMA.S_mse_1493274
