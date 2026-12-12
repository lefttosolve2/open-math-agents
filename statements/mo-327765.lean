import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# A nonsingular flow with neither closed transversals nor invariant volume
Source: https://mathoverflow.net/questions/327765

On S³ start with the Hopf circle flow of period one. In the preimage
of a coordinate disk on S² write the product coordinates as θ,x,y.
Replace ∂θ there by
  ∂θ − log(2) χ(x,y) x ∂x
where χ is smooth with compact support in the disk and equal to one
on the square |x|,|y| ≤ r for some r > 0. This agrees across the seam,
and its θ component never vanishes. For the time-one map T the square
times the circle (B below) maps into itself, x being halved there.
The strip W in B where r/2 < x < r has nonempty interior. Hence any
smooth positive volume on the compact manifold is finite and gives W
positive measure. We prove that T cannot preserve such a measure.

For the other assertion consider any connected closed embedded
transverse sphere or torus S. It separates S³. All crossings have
the same sign by connectedness and transversality, so it cannot meet
a periodic orbit (crossings by a closed curve must balance). In
particular T fixes no point of S. Outside the product chart T is
the identity. Inside, dy is nowhere zero and kills the field. Thus
on the transverse tangent plane it cannot vanish, giving a curve
in S with nonzero y derivative at each such point. We show these
two properties impossible for any nonempty compact S. The coordinates
below may be extended arbitrarily where they are not used.

This addresses sufficiency, without presuming the listed conditions
are necessary (constant flows on a torus can preserve volume).
-/

open Filter MeasureTheory Set
namespace OMA.S_mo_327765

theorem main : ∀ {M : Type} [MeasurableSpace M] [TopologicalSpace M]
    (T : M → M) (x y : M → ℝ) (B : Set M) (r : ℝ),
    (∀ p ∈ B, T p ∈ B ∧ x (T p) = x p / 2) →
    (let W := {p ∈ B | r/2 < x p ∧ x p < r}
     ∀ μ : Measure M, IsFiniteMeasure μ → MeasurableSet W → μ W ≠ 0 →
       ¬ MeasurePreserving T μ μ) ∧
    ∀ S : Set M, S.Nonempty → IsCompact S → ContinuousOn y S →
      (∀ p ∈ S, T p ≠ p) →
      ¬ (∀ p ∈ S, T p ≠ p → ∃ (γ : ℝ → M) (d : ℝ), γ 0 = p ∧
        (∀ t, γ t ∈ S) ∧ d ≠ 0 ∧ HasDerivAt (y ∘ γ) d 0) := by
  sorry

end OMA.S_mo_327765
