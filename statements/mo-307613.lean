import Mathlib

/-!
# Generator and covariance of a constant-coefficient Ornstein-Uhlenbeck process
Source: https://mathoverflow.net/questions/307613

The Ornstein-Uhlenbeck process dX = -A X dt + B dW (A : n x n, B : n x m constant) has generator
L f(x) = -(A x) . grad f(x) + (1/2) tr(B B^T Hess f(x)).  Its stationary covariance (the covariance
operator, i.e. the inverse of the precision operator) is the matrix
Sigma = int_0^infty exp(-tA) B B^T exp(-tA)^T dt, which exists when exp(-tA) decays exponentially.

The claim below is the precise relation between the generator data (A, B) and the covariance:
Sigma is symmetric positive semidefinite, it solves the Lyapunov equation A Sigma + Sigma A^T = B B^T,
and it is the unique solution of that equation.  This is the classical Lyapunov-equation relationship
between the drift (generator) and the stationary covariance of an OU process.
-/

namespace OMA.S_mo_307613

open Matrix

/-- The covariance matrix `int_0^infty exp(-tA) Q exp(-tA)^T dt` (entrywise integral). -/
noncomputable def stationaryCov {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ t in Set.Ioi (0 : ℝ),
    (NormedSpace.exp (-(t • A)) * Q * (NormedSpace.exp (-(t • A)))ᵀ) i j

theorem main : ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
    (∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ i j,
      |NormedSpace.exp (-(t • A)) i j| ≤ C * Real.exp (-(c * t))) →
    (stationaryCov A (B * Bᵀ)).PosSemidef ∧
    A * stationaryCov A (B * Bᵀ) + stationaryCov A (B * Bᵀ) * Aᵀ = B * Bᵀ ∧
    ∀ S : Matrix (Fin n) (Fin n) ℝ, A * S + S * Aᵀ = B * Bᵀ → S = stationaryCov A (B * Bᵀ) := by
  sorry

end OMA.S_mo_307613
