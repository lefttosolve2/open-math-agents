import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Summing zetas at negative arguments by accelerated Borel–Leroy transformation
Source: https://mathoverflow.net/questions/127968
Credit: Gottfried Helms (question and the order-one case), @siddsg7 (general transform).

Write m = −r < 0. Use the sum given by Borel–Leroy transformation with
moments Γ(rk) for k ≥ 1. The first identity below matches every original
coefficient. Removing these moments and multiplying by t^(rk) gives the
imaginary part of a geometric Dirichlet kernel at
z = exp(iπr/2) (t/(2π))^r, scaled by r/π. The final step integrates
against exp(−t) dt/t. This chooses a summation convention for a divergent
series. When the phase is real, take the identically zero imaginary part,
as all the original zeta values then vanish.

Each mode with frequency j contributes z/(j (j^r − z)). For any specified
argument, evaluate the first J modes directly, choosing J so that
ρ = ‖z‖ (J+1)^(-r) < 1. The rest is an absolutely convergent series of
positive-argument zeta values minus those first J Dirichlet terms, with
a geometric bound on every term. For J = 0 this recovers the transformed
power series on its original disk. Taking larger J continues it to any
radius, with ρ as small as desired.
-/
namespace OMA.S_mo_127968
open Real MeasureTheory
noncomputable section

def phase (r : ℝ) : ℂ := Complex.exp (↑(π * r / 2) * Complex.I)
def d (r : ℝ) (j : ℕ) : ℝ := (j + 1 : ℝ) ^ (-r)
def w (r : ℝ) (j : ℕ) : ℝ := d r j / (j + 1 : ℝ)
def coeff (r : ℝ) (J k : ℕ) : ℝ := ∑' n : ℕ, w r (n + J) * d r (n + J) ^ k
def mode (r : ℝ) (z : ℂ) (j : ℕ) : ℂ := ↑(w r j) * z / (1 - ↑(d r j) * z)
def amplitude (r t : ℝ) : ℝ := (2 * π) ^ (-r) * t ^ r
def kernel (r t : ℝ) : ℝ :=
  ∑' j, (mode r (↑(amplitude r t) * phase r) j).im
def integrand (r t : ℝ) : ℝ := (r / π) * (Real.exp (-t) / t * kernel r t)

def Claim : Prop := ∀ r : ℝ, 0 < r →
  (∀ k : ℕ, let h := r * (k + 1 : ℝ);
            -riemannZeta (-(h : ℂ)) / (k + 1 : ℂ) =
              ↑(Real.Gamma h * ((2 * π) ^ (-r)) ^ (k+1) * (r / π) *
                (phase r ^ (k+1)).im * coeff r 0 k)) ∧
  (∀ J k : ℕ, riemannZeta (↑(1 + r * (k + 1 : ℝ)) : ℂ) =
    ↑((∑ j ∈ Finset.range J, w r j * d r j ^ k) + coeff r J k)) ∧
  (∀ (z : ℂ) (J : ℕ), ‖z‖ * d r J < 1 →
    HasSum (fun k : ℕ => ↑(coeff r J k) * z ^ (k+1))
      (∑' n, mode r z (n+J)) ∧
    ((∑' j, (mode r z j).im) = (∑ j ∈ Finset.range J, (mode r z j).im) +
      (∑' k : ℕ, ↑(coeff r J k) * z ^ (k+1)).im) ∧
    ∀ k : ℕ, ‖↑(coeff r J k) * z ^ (k+1)‖ ≤
      coeff r J 0 * ‖z‖ * (‖z‖ * d r J) ^ k) ∧
  IntegrableOn (integrand r) (Set.Ioi 0)

theorem main : Claim := by
  sorry
end
end OMA.S_mo_127968
