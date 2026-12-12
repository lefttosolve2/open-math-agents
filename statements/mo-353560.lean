import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Continuous

/-!
# An absolutely continuous invariant measure for a minimal suspension
Source: https://mathoverflow.net/questions/353560
Use the Furstenberg example suggested at https://mathoverflow.net/a/353811
and in the comments. The input from Furstenberg, Strict ergodicity and
transformation of the torus (1961), is a smooth minimal torus diffeomorphism
preserving, but not ergodic for, area ν. In particular there is an
invariant Borel A of intermediate measure. If necessary intersect all
integer translates of a mod-null invariant set to get exact invariance.

Take the unit roof suspension X, a compact smooth mapping torus. Its
vertical field never vanishes. Product volume descends since the gluing
map preserves area, and a Riemannian metric can be conformally scaled
to that volume. O n is the nth iterate downstairs. In the half-open
fundamental domain write base for projection to the torus and slice s
for the inclusion at height s, continued for all real s by the gluing.
Projection is only measurable. Translation by t changes base by an
integer iterate (the integer part of height plus t), while a suitable
time reaches every integer iterate at any prescribed slice.

From these coordinate laws we prove minimality in the quotient topology
and obtain a nontrivial invariant restriction σ of volume. Its density
is the indicator of B and hence is in L¹ and not a.e. constant.
-/

open MeasureTheory Set
namespace OMA.S_mo_353560

theorem main : ∀ {Z X : Type} [MeasurableSpace Z] [MeasurableSpace X]
    [TopologicalSpace Z] [TopologicalSpace X]
    (ν : Measure Z) (μ : Measure X) [IsProbabilityMeasure μ]
    (O : ℤ → Z → Z) (A : Set Z) (T : ℝ → X → X)
    (base : X → Z) (slice : ℝ → Z → X),
    (∀ z, DenseRange (fun n => O n z)) →
    MeasurableSet A → 0 < ν A → ν A < 1 → (∀ n, O n ⁻¹' A = A) →
    MeasurePreserving base μ ν → (∀ t, MeasurePreserving (T t) μ μ) →
    (∀ x t, ∃ n, base (T t x) = O n (base x)) →
    (∀ s, Continuous (slice s)) → (∀ y, ∃ s z, slice s z = y) →
    (∀ x s n, ∃ t, T t x = slice s (O n (base x))) →
    (∀ x, DenseRange (fun t => T t x)) ∧
    ∃ B : Set X, MeasurableSet B ∧ 0 < μ B ∧ 0 < μ Bᶜ ∧
      μ.restrict B ≪ μ ∧ ∀ t, MeasurePreserving (T t) (μ.restrict B) (μ.restrict B) := by
  sorry

end OMA.S_mo_353560
