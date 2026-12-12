import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Resolvent kernels off the diagonal

Source https://mathoverflow.net/questions/328708
Question by geometricK. Argument and formalization by @siddsg7.

Yes locally, with interior estimates. There is no global bound even
for points exactly one unit apart, already on the line.

Here is the local Hilbert space formulation. Take disjoint balls, E and
F their L² spaces and T the restriction of (D+i)⁻¹ from E to F by zero
extension. Its norm is at most one by self-adjointness. Its outputs
solve (D+i)u=0 inside the second ball and the adjoint outputs solve
(D−i)v=0 inside the first. The only local PDE input is the standard
interior elliptic estimate for smooth coefficients: on any smaller
concentric ball, values and first derivatives of homogeneous solutions
are bounded by a constant times their L² norm on the larger ball.
Thus evaluation on the closed solution subspace, extended by orthogonal
projection, gives norm-continuous dual-valued maps eX, eY on the smaller
balls X, Y. The pairing hypothesis just states the L² inner product
against inputs supported inside Y. The formula gives a jointly continuous
kernel there with pointwise bound the product of evaluation norms.
Such rectangles cover the complement of the diagonal. For systems
take the two evaluations component by component.

For the global counterexample conjugate the standard self-adjoint
momentum operator −i d/dx on the line by pullback with half densities
U along a smooth increasing diffeomorphism f. This gives the first-order
elliptic operator −i (f′)⁻¹ᐟ² d/dx (f′)⁻¹ᐟ². The conjugation preserves
the smooth compactly supported core. Below we verify the L² isometry,
the transformed integral kernel and its inverse identity on this core,
using shifted for the free operator plus i. The example has f(n)=n but
f′(n)=1+n² for integers n, producing unbounded values at separation one.
-/

namespace OMA.S_mo_328708

open MeasureTheory
open scoped ContDiff

def LocalBound : Prop :=
  ∀ (E F X Y : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure Y) (T : E →L[ℂ] F) (eX : X → (F →L[ℂ] ℂ))
    (eY : Y → (E →L[ℂ] ℂ)) (rep : E → Y → ℂ) (supported : E → Prop),
    ‖T‖ ≤ 1 → Continuous eX → Continuous eY →
    (∀ g f, supported f →
      inner ℂ (ContinuousLinearMap.adjoint T g) f =
        ∫ y, star (eY y (ContinuousLinearMap.adjoint T g)) * rep f y ∂μ) →
    ∃ K : X × Y → ℂ, Continuous K ∧
      (∀ x y, ‖K (x, y)‖ ≤ ‖eX x‖ * ‖eY y‖) ∧
      ∀ x f, supported f → eX x (T f) = ∫ y, K (x, y) * rep f y ∂μ

noncomputable def free (x y : ℝ) : ℂ :=
  if x < y then -Complex.I * (Real.exp (x - y) : ℂ) else 0

noncomputable def shifted (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  -Complex.I * deriv u x + Complex.I * u x

noncomputable def U (f : ℝ → ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.sqrt (deriv f x) : ℂ) * u (f x)

noncomputable def kernel (f : ℝ → ℝ) (x y : ℝ) : ℂ :=
  (Real.sqrt (deriv f x) : ℂ) * (Real.sqrt (deriv f y) : ℂ) * free (f x) (f y)

def Claim : Prop :=
  LocalBound ∧
  ∃ f : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧ StrictMono f ∧
    (∀ x, 1 / 2 ≤ deriv f x) ∧
    Function.Bijective (U f) ∧
    (∀ u : ℝ → ℂ, (ContDiff ℝ ∞ (U f u) ∧ HasCompactSupport (U f u)) ↔
      (ContDiff ℝ ∞ u ∧ HasCompactSupport u)) ∧
    (∀ u : ℝ → ℂ, (Integrable (fun x => ‖U f u x‖ ^ 2) ↔ Integrable (fun x => ‖u x‖ ^ 2)) ∧
      (∫ x, ‖U f u x‖ ^ 2) = ∫ x, ‖u x‖ ^ 2) ∧
    (∀ (u : ℝ → ℂ) (x : ℝ),
      (∫ y, kernel f x y * U f u y) = U f (fun z => ∫ y, free z y * u y) x) ∧
    (∀ u : ℝ → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
      ∀ x, (∫ y, kernel f x y * U f (shifted u) y) = U f u x) ∧
    ∀ C : ℝ, ∃ x : ℝ, C < ‖kernel f x (x + 1)‖

theorem main : Claim := by
  sorry

end OMA.S_mo_328708
