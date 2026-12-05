import Mathlib

/-!
# 1/√1 + 1/√2 + ⋯ + 1/√n ≥ √n

The question asks for a proof of `1/√1 + 1/√2 + 1/√3 + ⋯ + 1/√n ≥ √n`.
Formalized here for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2149448
-/

namespace OMA.S_mse_2149448

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, 1 / Real.sqrt k ≥ Real.sqrt n := by
  sorry

end OMA.S_mse_2149448
