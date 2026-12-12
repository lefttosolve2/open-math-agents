import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Invariant measures for stable Lévy equations

Source https://mathoverflow.net/questions/376961 by gradstudent
Formalization and calculation by @siddsg7.
Reference for the Fourier formulation of the transition law and invariance:
D. Applebaum, Infinite dimensional Ornstein-Uhlenbeck processes driven
by Lévy processes, §§3, 6 (in particular Theorem 6.1),
https://eprints.whiterose.ac.uk/id/eprint/93442/7/PS-2014-249.pdf

Use the characteristic-function formulation of the mild equation.
L₁ has law μ, with real log characteristic function −Ψ. At frequency u
the deterministic evolution contributes the initial characteristic
function at S(t)*u. Independent increments contribute exp of the integral
of −Ψ(c S(s)*u) in the lag s: step kernels give the product of increment
characteristic functions, then pass to the integral. Equality on these
tests is equality in law. No stochastic paths are needed for this version.

The original equation is R(t) = identity. More generally take
f(x) = −b x + Kx, where b > 0 and exp(tK)* = R(t) is an orthogonal
symmetry of Ψ. For isotropic noise this permits every skew matrix K.
We only need the two pointwise symmetry identities. We obtain the same
unique invariant probability in this entire class, namely L₁ scaled by
c / (α b)^(1/α).

Take c = σ η^((α−1)/α). The question puts this scale BOTH in L and in
front of dL. A coordinate with scale c therefore has stationary scale
c² / (α b)^(1/α). Symmetric α-stable in vector form means homogeneous
characteristic exponent on all rays. Stability of coordinates alone
does not specify a joint stable law. With only marginal information
apply the same theorem to each scalar equation, using E = ℝ, R = id.
No independence of coordinates is required.
-/

namespace OMA.S_mo_376961

open MeasureTheory

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

def flow (b : ℝ) (R : ℝ → E → E) (t : ℝ) (u : E) :=
  Real.exp (-(b * t)) • R t u

def Stationary (b c : ℝ) (R : ℝ → E → E) (Ψ : E → ℝ) (ν : Measure E) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ t : ℝ, 0 ≤ t → ∀ u : E,
    charFun ν (flow b R t u) *
      (Real.exp (-(∫ s in (0 : ℝ)..t, Ψ (c • flow b R s u))) : ℂ) =
      charFun ν u

def Claim : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (α b c : ℝ), 0 < α → α ≤ 2 → 0 < b → 0 < c →
    ∀ (μ : Measure E) [IsProbabilityMeasure μ] (Ψ : E → ℝ),
    (∀ u, charFun μ u = (Real.exp (-Ψ u) : ℂ)) →
    (∀ (r : ℝ), 0 < r → ∀ u, Ψ (r • u) = r ^ α * Ψ u) →
    ∀ R : ℝ → E → E, (∀ t u, ‖R t u‖ = ‖u‖) → (∀ t u, Ψ (R t u) = Ψ u) →
    let ν := μ.map (fun x => (c ^ α / (α * b)) ^ α⁻¹ • x)
    Stationary b c R Ψ ν ∧
    (∀ u, charFun ν u = (Real.exp (-(c ^ α / (α * b) * Ψ u)) : ℂ)) ∧
    ∀ ρ, Stationary b c R Ψ ρ → ρ = ν

theorem main : Claim := by
  sorry

end
end OMA.S_mo_376961
