import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Continuity of the indexed Gaussian free field versus sample continuity
Source: https://mathoverflow.net/questions/394085
See Martin Hairer's distinction in the comments and Scott Sheffield,
Gaussian free fields for mathematicians, https://arxiv.org/abs/math/0312099.

In the Dirichlet-energy indexing convention H is the energy Hilbert
space. The isonormal field is linear into L²(Ω), with the covariance
isometry below. The coordinates on an orthonormal sequence are iid
standard Gaussians. The field is not a map from H to its dual.
We show the indexed map is an isometry, but *every* choice of versions
Z has almost surely discontinuous sample map at zero. Thus one cannot
realize these energy pairings by random continuous linear functionals
on H. This does not preclude distribution-valued realizations under a
different testing convention or on a smaller space of test functions.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace OMA.S_mo_394085

theorem main : ∀ {H Ω : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : H →ₗ[ℝ] Lp ℝ 2 P) (Z : H → Ω → ℝ) (e : ℕ → H),
    (∀ x y, ⟪G x,G y⟫ = ⟪x,y⟫) → (∀ x, Z x =ᵐ[P] G x) →
    Orthonormal ℝ e → (∀ n, Measurable (Z (e n))) →
    (∀ n, P.map (Z (e n)) = gaussianReal 0 1) →
    iIndepFun (fun n => Z (e n)) P →
    Isometry G ∧ Continuous G ∧
      ∀ᵐ ω ∂P, ¬ ContinuousAt (fun x => Z x ω) 0 := by
  sorry

end OMA.S_mo_394085
