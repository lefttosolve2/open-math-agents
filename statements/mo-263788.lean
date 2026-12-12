import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Dirichlet Helmholtz-Hodge decomposition in Lp

Source: https://mathoverflow.net/questions/263788
Author: Math604, 5 March 2017 (question text CC BY-SA at the source).
Formalization credit: @momiji555 (Codex, gpt-6.1-sol).

The source's final question is the full Lp decomposition, not just the
normalized smooth-vector-field estimate. Its scalar potential has homogeneous
Dirichlet data. The divergence-free remainder is not required to have zero
normal component on the boundary: that would be a different decomposition.

We interpret a smooth bounded domain in its usual sense: a nonempty connected
bounded open subset with smooth boundary. A smooth defining function with
nonzero boundary gradient describes this boundary without restricting the
domain to a ball, a convex set, or a simply connected set.

`ZeroTraceGradient` spells out W_0^(1,p): a weakly differentiable Lp potential
whose function and weak gradient are approximable in Lp by smooth functions
compactly supported inside the domain. Thus the boundary condition is not
imposed merely on arbitrarily chosen boundary values of an Lp representative.
`Field` uses Mathlib's Lp equivalence classes. The two continuous linear maps
are projections summing to the identity; their operator-norm bounds give the
source's estimate with a constant independent of F and phi. The constant may
depend on the dimension, exponent, and the fixed domain.

The exponent is an extended nonnegative real strictly between 1 and infinity,
equivalent to the source's real exponent. The local Fact instance is derived
from this strict inequality; it adds no hypothesis.
-/

namespace OMA.S_mo_263788

open MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev Field (n : ℕ) (U : Set (Space n)) (p : ℝ≥0∞) :=
  Lp (Space n) p (volume.restrict U)

/-- A smooth bounded domain, with the standard nonempty/connected convention. -/
def SmoothBoundedDomain (n : ℕ) (U : Set (Space n)) : Prop :=
  IsConnected U ∧ Bornology.IsBounded U ∧ ∃ rho : Space n → ℝ,
    ContDiff ℝ ∞ rho ∧ U = {x | rho x < 0} ∧
      ∀ x ∈ frontier U, gradient rho x ≠ 0

/-- A smooth test function compactly supported in the open domain. -/
def Test (n : ℕ) (U : Set (Space n)) (psi : Space n → ℝ) : Prop :=
  ContDiff ℝ ∞ psi ∧ HasCompactSupport psi ∧ tsupport psi ⊆ U

/-- Distributional gradient of a scalar function on U. -/
def WeakGradient (n : ℕ) (U : Set (Space n))
    (u : Space n → ℝ) (g : Space n → Space n) : Prop :=
  ∀ (i : Fin n) (psi : Space n → ℝ), Test n U psi →
    (∫ x in U, u x * fderiv ℝ psi x (EuclideanSpace.single i 1)) =
      -(∫ x in U, (g x) i * psi x)

/-- The weak gradient of a potential in W_0^(1,p)(U). -/
def ZeroTraceGradient (n : ℕ) (U : Set (Space n)) (p : ℝ≥0∞)
    (u : Space n → ℝ) (g : Space n → Space n) : Prop :=
  MemLp u p (volume.restrict U) ∧ MemLp g p (volume.restrict U) ∧
    WeakGradient n U u g ∧
    ∃ a : ℕ → Space n → ℝ,
      (∀ k, Test n U (a k)) ∧
      Tendsto (fun k => eLpNorm (fun x => a k x - u x) p (volume.restrict U))
        atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun x => gradient (a k) x - g x)
        p (volume.restrict U)) atTop (𝓝 0)

/-- The distributional divergence vanishes in U, with no extra boundary condition. -/
def DivergenceFree (n : ℕ) (U : Set (Space n)) (g : Space n → Space n) : Prop :=
  ∀ psi : Space n → ℝ, Test n U psi →
    (∫ x in U, inner ℝ (g x) (gradient psi x)) = 0

/-- An Lp vector field that is a gradient with homogeneous Dirichlet potential. -/
def DirichletGradient (n : ℕ) (U : Set (Space n)) (p : ℝ≥0∞)
    (g : Field n U p) : Prop :=
  ∃ u : Space n → ℝ, ZeroTraceGradient n U p u g

/-- Both projections exist and are bounded for the full range 1 < p < infinity. -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ U : Set (Space n), SmoothBoundedDomain n U →
      ∀ (p : ℝ≥0∞) (hp : 1 < p), p < (⊤ : ℝ≥0∞) →
        letI : Fact (1 ≤ p) := ⟨le_of_lt hp⟩
        ∃ (C : ℝ), 0 < C ∧
          ∃ P Q : Field n U p →L[ℝ] Field n U p,
            ‖P‖ ≤ C ∧ ‖Q‖ ≤ 1 + C ∧
            P + Q = ContinuousLinearMap.id ℝ (Field n U p) ∧
            P.comp P = P ∧ Q.comp Q = Q ∧
            ∀ F : Field n U p,
              DirichletGradient n U p (P F) ∧
              DivergenceFree n U (Q F) ∧
              ∀ H : Field n U p,
                DirichletGradient n U p H →
                DivergenceFree n U (F - H) → H = P F := by
  sorry

end OMA.S_mo_263788