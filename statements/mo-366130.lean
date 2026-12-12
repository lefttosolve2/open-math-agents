import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Tomas's dyadic kernel bounds
Source: https://mathoverflow.net/questions/366130
P. A. Tomas, A restriction theorem for the Fourier transform, 1975.

Write R=2^k, d=n-1, a=d/2 and T=(K(x/R)-K(2x/R)) σ̂(x).
The first estimate below uses the standard sphere stationary phase
bound (or the Bessel formula) for σ̂, and the cutoff being constant
near zero. Convolution against L¹ now gives (1).

For (2) use Plancherel, so we need the supremum of the Fourier
transform of T. It is R^(d+1) times the integral against surface
measure of ψ(θ)=K̂(R(ξ-θ))-2^(-n)K̂(R(ξ-θ)/2), up to reflection.
Do not estimate the physical L¹ norm as proposed in (4).

Below Y is the sphere and r(θ)=R|ξ-θ|. Choose finite N covering the
sphere at this frequency. Use only Schwartz decay of ψ and the
elementary d-dimensional cap area bound (projection onto coordinate
planes in a finite graph cover). The proof finds the first cap for
each θ, dominates by a sum of indicators and integrates it. The
result is uniform in N and ξ, and grows only as R.
-/

open MeasureTheory Set Real
namespace OMA.S_mo_366130

theorem main : ∀ (R M D a : ℝ), 0 < R → 0 ≤ M → 0 ≤ D → 0 ≤ a →
    (∀ (x : ℝ) (u v s : ℂ), ‖u‖ ≤ M → ‖v‖ ≤ M →
      (x ≤ R → u = v) → (R < x → ‖s‖ ≤ D / x^a) →
      ‖(u-v)*s‖ ≤ 2*M*(D/R^a)) ∧
    ∀ {Y : Type} [MeasurableSpace Y] (σ : Measure Y) [IsFiniteMeasure σ]
      (d N : ℕ) (r : Y → ℝ) (ψ : Y → ℂ) (A : ℝ),
      0 ≤ A → Measurable r → (∀ y, 0 ≤ r y) → (∀ y, r y ≤ 2^N) →
      (∀ y, ‖ψ y‖ * (1+r y)^(d+1) ≤ M) →
      (∀ k : ℕ, σ.real {y | r y ≤ 2^k} ≤ A*((2:ℝ)^k/R)^d) →
      R^(d+1) * ‖∫ y, ψ y ∂σ‖ ≤ 2*(2^(d+1)*M*A)*R := by
  sorry

end OMA.S_mo_366130
