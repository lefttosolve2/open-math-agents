import Mathlib

/-!
# Extra regularity for the Poisson equation with inhomogeneous Neumann data

Source: https://mathoverflow.net/questions/149439
Credit: @treybeathard-jpg

The source asks whether every weak solution is in H² when the planar domain
is convex with piecewise smooth boundary, the forcing is in L², and the
outward Neumann datum is in the global H¹ᐟ² space of the boundary. Convexity
and nonemptiness imply simple connectivity. No boundedness assumption is
added. The standard bounded-domain interpretation can separately add that
hypothesis.

The local boundary convention uses regular smooth arcs defined up to their
endpoints. The boundary norm uses one-dimensional Hausdorff measure and the
Slobodeckij seminorm. The weak Neumann identity is tested against restrictions
of compactly supported smooth ambient functions. The existence of the weak
solution supplies the consistency condition on the data.
-/

namespace OMA.S_mo_149439

open MeasureTheory Set
open scoped ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def RegularArc (γ : ℝ → Plane) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ ∧ Set.InjOn γ (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv γ t ≠ 0

def PiecewiseSmoothBoundary (Ω : Set Plane) : Prop :=
  ∀ x ∈ frontier Ω, ∃ r > (0 : ℝ), ∃ γ₁ γ₂ : ℝ → Plane,
    RegularArc γ₁ ∧ RegularArc γ₂ ∧ γ₁ 0 = x ∧ γ₂ 0 = x ∧
      frontier Ω ∩ Metric.ball x r =
        (γ₁ '' Set.Icc 0 1 ∪ γ₂ '' Set.Icc 0 1) ∩ Metric.ball x r

noncomputable def boundaryMeasure (Ω : Set Plane) : Measure Plane :=
  (Measure.hausdorffMeasure 1).restrict (frontier Ω)

def HasBoundaryHalfDerivative (Ω : Set Plane) (g : Plane → ℝ) : Prop :=
  MemLp g 2 (boundaryMeasure Ω) ∧
    (∫⁻ x, (∫⁻ y, ENNReal.ofReal ((g x - g y) ^ 2 / dist x y ^ 2)
      ∂(boundaryMeasure Ω)) ∂(boundaryMeasure Ω)) < ∞

def SmoothTest (v : Plane → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v ∧ HasCompactSupport v

noncomputable def coordinateDerivative (v : Plane → ℝ) (j : Fin 2) (x : Plane) : ℝ :=
  fderiv ℝ v x (PiLp.single 2 j 1)

def HasWeakL2Gradient (Ω : Set Plane) (u : Plane → ℝ) (U : Plane → Plane) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ MemLp U 2 (volume.restrict Ω) ∧
    ∀ j : Fin 2, ∀ v : Plane → ℝ, SmoothTest v → tsupport v ⊆ Ω →
      (∫ x in Ω, u x * coordinateDerivative v j x) = -(∫ x in Ω, U x j * v x)

def HasWeakNeumannEquation (Ω : Set Plane) (f g : Plane → ℝ) (U : Plane → Plane) : Prop :=
  ∀ v : Plane → ℝ, SmoothTest v →
    (∫ x in Ω, ∑ j : Fin 2, U x j * coordinateDerivative v j x) =
      (∫ x in Ω, f x * v x) + (∫ x, g x * v x ∂(boundaryMeasure Ω))

/-- The affirmative proposition in the source question, with no boundedness assumption. -/
theorem main :
    ∀ (Ω : Set Plane), IsOpen Ω → Ω.Nonempty → Convex ℝ Ω →
      PiecewiseSmoothBoundary Ω →
      ∀ (f g u : Plane → ℝ) (U : Plane → Plane),
        MemLp f 2 (volume.restrict Ω) →
        HasBoundaryHalfDerivative Ω g →
        HasWeakL2Gradient Ω u U →
        HasWeakNeumannEquation Ω f g U →
        ∀ j : Fin 2, ∃ D : Plane → Plane, HasWeakL2Gradient Ω (fun x => U x j) D := by
  sorry

end OMA.S_mo_149439
