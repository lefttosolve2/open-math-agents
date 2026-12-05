import Mathlib

/-!
# If AB = BA² and B⁵ = I with A invertible, then A³¹ = I

The question: if `A` and `B` are nonsingular matrices with `AB = BA²` and `B⁵ = I`, prove `A³¹ = I`. Stated for real `n × n` matrices. By induction `AᵐB = BA^{2m}`, then `ABᵏ = BᵏA^{2ᵏ}`; with `k = 5` this gives `A = A³²`, and cancelling the invertible `A` gives `A³¹ = I`.

Source: https://math.stackexchange.com/questions/814499
-/

namespace OMA.S_mse_814499

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det → IsUnit B.det → A * B = B * A ^ 2 → B ^ 5 = 1 → A ^ 31 = 1 := by
  sorry

end OMA.S_mse_814499
