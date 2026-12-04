import Mathlib

/-!
# 10200300040000100004000300201 is not a perfect square

The question asks how to prove that `10200300040000100004000300201` is not a perfect square.
Formalized here as: no natural `k` has `k^2` equal to it.

Source: https://math.stackexchange.com/questions/266507
-/

namespace OMA.S_mse_266507

theorem main : ¬ ∃ k : ℕ, k ^ 2 = 10200300040000100004000300201 := by
  sorry

end OMA.S_mse_266507
