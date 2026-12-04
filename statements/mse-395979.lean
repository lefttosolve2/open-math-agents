import Mathlib

/-!
# 1/√1 + 1/√2 + ... + 1/√100 < 20

The question asks to prove `1/√1 + 1/√2 + ... + 1/√100 < 20`.
Formalized as a finite sum over natural `k = 1, ..., 100` in ℝ.

Source: https://math.stackexchange.com/questions/395979
-/

namespace OMA.S_mse_395979

theorem main : ∑ k ∈ Finset.Icc (1 : ℕ) 100, (1 : ℝ) / Real.sqrt (k : ℝ) < 20 := by
  sorry

end OMA.S_mse_395979
