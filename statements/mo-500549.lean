import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Helffer–Sjöstrand pairing at generalized eigenvalues

Source https://mathoverflow.net/questions/500549
Question by User236584. Argument and formalization by @siddsg7.

Use the linear dual convention. Write A for the operator on the test
space. The obstruction below needs only linearity. If α belongs to the
Hilbert resolvent, that resolvent at α cannot map a test vector φ back
into the test space whenever the eigenfunctional sees φ.

Use centered coordinates w = z − α, F(w) = f̃(α + w), with f̃ a smooth
compactly supported extension. The scalar integral converges absolutely
even without almost analyticity. Its value is F(0), which for nonreal
α is extension dependent. For any closed spectral set S missing α, a
smooth bump can be one at α but vanish on a neighborhood of S, where
the Hilbert space calculus reads its data. In particular, for nonreal
α take S to be the entire real axis. Then this bump and zero are both
almost analytic extensions of zero. For real α in a spectral gap, take
the real-axis trace of the bump as f and any compactly supported almost
analytic extension. The value at α is still one but f(A) is zero.

A sufficient extra condition is that the weighted resolvent has a weak
integral in the test space representing the Hilbert calculus. We prove
the resulting pairing rule under just the corresponding scalar
interchange, and no nuclearity or norm hypotheses. Indeed the weighted
resolvent equation is only required almost everywhere. This separates
the convergence of a scalar integral from invariance and interchange.

A concrete sufficient condition, also proved here, is absolute Bochner
integrability of the weighted resolvent in some Banach space B mapping
continuously into the test space by j. Only continuity of L after j is
needed in the proof. When j maps continuously into the Hilbert space as
well, its integral represents the given Hilbert calculus by continuity.

Such off-spectrum eigenfunctionals really occur. For example take
multiplication by x on L² of the interval [−1,1], with entire functions
as tests, embedded by restriction. This embedding is injective by
analyticity and dense by polynomial approximation. The test topology
can be defined by sums of absolute Taylor coefficients weighted by mⁿ
for m = 1, 2, ... . It is nuclear since the inclusion between successive
weighted sequence spaces has summable diagonal (m/(m+1))ⁿ. Evaluation
at any complex α is a continuous eigenfunctional and sees the constant
one. The universal obstruction below does not depend on this example.

For the related approach via analytically continued resolvents see
H. Chiba, Advances in Mathematics 273 (2015), 324–379,
https://www.sciencedirect.com/science/article/pii/S0001870815000031 .
-/

namespace OMA.S_mo_500549

open MeasureTheory Set Complex
open scoped ContDiff

noncomputable def barD (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  (fderiv ℝ F w 1 + I * fderiv ℝ F w I) / 2

noncomputable def scalar (F : ℂ → ℂ) (w : ℂ) : ℂ := barD F w / w

def Test (F : ℂ → ℂ) : Prop := ContDiff ℝ ∞ F ∧ HasCompactSupport F

def Claim : Prop :=
  (∀ F : ℂ → ℂ, Test F → Integrable (scalar F) ∧
    -(Real.pi : ℂ)⁻¹ * (∫ w, scalar F w) = F 0) ∧
  ∀ (E : Type) [AddCommGroup E] [Module ℂ E]
    (A : E →ₗ[ℂ] E) (L : E →ₗ[ℂ] ℂ) (α : ℂ) (φ : E),
    (∀ x, L (A x) = α * L x) → L φ ≠ 0 →
    (¬ ∃ u, α • u - A u = φ) ∧
    (∀ (F : ℂ → ℂ) (u : ℂ → E) (y : E), Test F →
      (∀ᵐ w, (α + w) • u w - A (u w) = barD F w • φ) →
      Integrable (fun w => L (u w)) ∧
      (L y = -(Real.pi : ℂ)⁻¹ * (∫ w, L (u w)) ↔ L y = F 0 * L φ)) ∧
    (∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
      (j : B →ₗ[ℂ] E) (F : ℂ → ℂ) (v : ℂ → B), Test F →
      Continuous (fun x => L (j x)) → Integrable v →
      (∀ᵐ w, (α + w) • j (v w) - A (j (v w)) = barD F w • φ) →
      L (j (-(Real.pi : ℂ)⁻¹ • ∫ w, v w)) = F 0 * L φ) ∧
    (∀ S : Set ℂ, IsClosed S → α ∉ S →
      ∃ F : ℂ → ℂ, Test F ∧ F 0 = 1 ∧
        (∀ z ∈ S, z - α ∉ tsupport F) ∧
        -(Real.pi : ℂ)⁻¹ * (∫ w, scalar F w * L φ) ≠ L 0)

theorem main : Claim := by
  sorry

end OMA.S_mo_500549
