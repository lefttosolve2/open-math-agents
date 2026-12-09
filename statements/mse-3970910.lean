import Mathlib

/-!
# If AB − BA = I, then AᵏB − BAᵏ = kAᵏ⁻¹ for k ≥ 1

The question: for linear operators `A, B` with `AB − BA = I`, prove `AᵏB − BAᵏ = kAᵏ⁻¹` for every positive integer `k`. Stated in any ring, which covers linear operators on a space. Induction: `Aᵏ⁺¹B − BAᵏ⁺¹ = A(AᵏB − BAᵏ) + (AB − BA)Aᵏ = kAᵏ + Aᵏ`.

Source: https://math.stackexchange.com/questions/3970910
-/

namespace OMA.S_mse_3970910

theorem main : ∀ (R : Type) [Ring R] (A B : R), A * B - B * A = 1 → ∀ k : ℕ, 1 ≤ k → A ^ k * B - B * A ^ k = (k : R) * A ^ (k - 1) := by
  sorry

end OMA.S_mse_3970910
