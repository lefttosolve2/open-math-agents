import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# A constant appearing in Dwork's work on the Bessel equation
Source: https://mathoverflow.net/questions/489870

The identity is `γ = -2p Γₚ′(0)`. The coefficient of degree `n` in
`exp(π(t - t^p))` is computed by rescaling the coefficient of degree `n`
in `exp(t + t^p/p)` by `π^n`, since `π^(p-1) = -p` implies
`π^p/p = -π`.

The derivative is that of Morita's Gamma function on the neighborhood
`pℤₚ` of zero. Its germ is specified by continuous interpolation
of its values at `-pn` for natural `n`. Morita's recurrence, starting
at `Γₚ(0) = 1`, gives `Γₚ(-pn) = (-1)^n p^n n!/(pn)!`
by separating the multiples of `p` from the other factors.
The negative multiples of `p` are dense in this neighborhood.
The statement asserts convergence of the Dwork series for every
complete algebraically closed valued extension and every choice of root.
-/

namespace OMA.S_mo_489870

open scoped BigOperators

/-- The degree `n` coefficient of the formal series `exp(t + t^p/p)`. -/
def expCoeff (p n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n / p + 1),
    1 / ((p : ℚ) ^ (n / p - j) * ((n / p - j).factorial : ℚ) *
      ((p * j + n % p).factorial : ℚ))

/-- The degree `n` coefficient of Dwork's exponential. -/
def dworkCoeff {K : Type*} [Field K] [CharZero K] (p : ℕ) (π : K) (n : ℕ) : K :=
  π ^ n * (expCoeff p n : K)

/-- The summand of Dwork's constant indexed by `m = n+1`. -/
def dworkTerm {K : Type*} [Field K] [CharZero K] (p : ℕ) (π : K) (n : ℕ) : K :=
  2 * (-1) ^ n * (n.factorial : K) * dworkCoeff p π ((n + 1) * p) / π ^ (n + 1)

/-- The interpolation values of Morita's Gamma function on negative multiples of `p`. -/
noncomputable def moritaValue (p : ℕ) [Fact p.Prime] (n : ℕ) : ℚ_[p] :=
  (-(p : ℚ_[p])) ^ n * (n.factorial : ℚ_[p]) / ((p * n).factorial : ℚ_[p])

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      ∃ (Γ : ℚ_[p] → ℚ_[p]) (D : ℚ_[p]),
        ContinuousOn Γ (Metric.closedBall 0 ‖(p : ℚ_[p])‖) ∧
        (∀ n : ℕ, Γ (-(p : ℚ_[p]) * (n : ℚ_[p])) = moritaValue p n) ∧
        HasDerivAt Γ D 0 ∧
        ∀ (K : Type*) [NormedField K] [CharZero K] [CompleteSpace K] [IsAlgClosed K]
          [NormedAlgebra ℚ_[p] K] (π : K), π ^ (p - 1) = -(p : K) →
          HasSum (dworkTerm p π) (algebraMap ℚ_[p] K (-(2 : ℚ_[p]) * p * D)) := by sorry

end OMA.S_mo_489870
