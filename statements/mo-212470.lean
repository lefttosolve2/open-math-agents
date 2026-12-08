import Mathlib

/-!
# Are functions whose partial derivatives are simple functions dense in $W^{1,\infty}$?

Source: https://mathoverflow.net/questions/212470
Credit: @bufoproover

In a 2D domain, are the functions whose partial derivatives are simple functions dense in
$W^{1,\infty}$?

A domain is a nonempty open connected subset Ω of the Euclidean plane, with Lebesgue
measure restricted to Ω. All functions are real-valued. They are represented by functions
on the plane, and their values outside Ω are irrelevant. The two coordinate directions
are indexed by `Fin 2`, with indices 0 and 1.

Membership in $W^{1,\infty}$ means that the function and both weak partial derivatives
belong to $L^\infty$. The weak partials are specified by integration by parts against
every smooth test function compactly supported in Ω.

The affirmative statement is that for every such function and every real ε > 0 there
is another function in $W^{1,\infty}$ whose weak partials each agree almost everywhere
with a measurable finite-valued function. The $L^\infty$ errors in the function and
in each of the two weak partials must all be strictly less than ε. No piecewise
linearity is required.
-/

namespace OMA.S_mo_212470

open MeasureTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def SobolevData (Ω : TopologicalSpace.Opens Plane)
    (u : Plane → ℝ) (du : Fin 2 → Plane → ℝ) : Prop :=
  let μ := volume.restrict (Ω : Set Plane)
  MemLp u ⊤ μ ∧
    ∀ i : Fin 2, MemLp (du i) ⊤ μ ∧
      ∀ φ : TestFunction Ω ℝ ⊤,
        (∫ x, u x * fderiv ℝ (φ : Plane → ℝ) x (EuclideanSpace.single i (1 : ℝ)) ∂μ) =
          -(∫ x, du i x * φ x ∂μ)

theorem main :
    ∀ (Ω : TopologicalSpace.Opens Plane), IsConnected (Ω : Set Plane) →
      ∀ (u : Plane → ℝ) (du : Fin 2 → Plane → ℝ), SobolevData Ω u du →
        ∀ ε : ℝ, 0 < ε →
          let μ := volume.restrict (Ω : Set Plane)
          ∃ (v : Plane → ℝ) (dv : Fin 2 → Plane → ℝ),
            SobolevData Ω v dv ∧
            (∀ i : Fin 2, ∃ s : SimpleFunc Plane ℝ, dv i =ᵐ[μ] (s : Plane → ℝ)) ∧
            eLpNorm (fun x => u x - v x) ⊤ μ < ENNReal.ofReal ε ∧
            ∀ i : Fin 2, eLpNorm (fun x => du i x - dv i x) ⊤ μ < ENNReal.ofReal ε := by
  sorry

end OMA.S_mo_212470
