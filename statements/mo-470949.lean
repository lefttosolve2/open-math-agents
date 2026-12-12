import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# Random covariance matrices from a renewal process
Source: https://mathoverflow.net/questions/470949
Credit: @siddsg7

Use uniform bit strings of length n, so successive waiting times are
independent and equal to one or two with probability one half each.
At the j-th arrival time T_j sample the variance T_j^(-α). These are
the conditional variances of independent centered coordinates given
the clock. In any fixed orthonormal basis Q the conditional covariance
is Q diag(T_j^(-α)) Qᵀ. All 2^n samples are distinct.

The ordered eigenvalues of each positive semidefinite sample are its
singular values. We give deterministic two-sided bounds, uniform in
dimension and in every draw. Ranks start at 1, so rank i.val + 1
corresponds to i : Fin n.
-/

namespace OMA.S_mo_470949
open Matrix
variable {n : ℕ}

def arrival (bits : Fin n → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => arrival bits k + if h : k < n then (if bits ⟨k,h⟩ then 2 else 1) else 1

noncomputable def variance (α : ℝ) (bits : Fin n → Bool) (i : Fin n) : ℝ :=
  (arrival bits (i.val + 1) : ℝ) ^ (-α)

noncomputable def sample (α : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (bits : Fin n → Bool) :=
  Q * diagonal (variance α bits) * Q.transpose

def Claim : Prop :=
  ∀ (α : ℝ), 0 < α → ∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ),
    Q.transpose * Q = 1 →
    Function.Injective (sample α Q) ∧
    ∀ bits : Fin n → Bool, (sample α Q bits).PosSemidef ∧
      StrictAnti (variance α bits) ∧
      (sample α Q bits).charpoly =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (variance α bits i)) ∧
      ∀ i : Fin n, (2 : ℝ)^(-α) * ((i.val : ℝ) + 1)^(-α) ≤ variance α bits i ∧
        variance α bits i ≤ ((i.val : ℝ) + 1)^(-α)

theorem main : Claim := by
  sorry

end OMA.S_mo_470949
