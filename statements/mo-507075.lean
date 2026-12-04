import Mathlib

/-!
# Quotient via a proper finite map

Source: https://mathoverflow.net/questions/507075
Credit: @bufoproover

Let X and Y be topological spaces and let f : X → Y be a continuous proper
finite map. Finite means that each fiber over a point of Y is finite. Identify
x and x′ exactly when f x = f x′, and give the set of equivalence classes the
quotient topology. Give the image f(X) the subspace topology from Y.

Question 1. Must the quotient and the image be homeomorphic? This asks for
existence of a homeomorphism, not necessarily a specified one. The answer is
yes if proper means universally closed, as in Mathlib for continuous maps.
It is no in general if proper only means that every compact subset of Y has
compact preimage, with no separation assumptions on X or Y.

Question 2. Suppose in addition that X and Y are smooth manifolds and f is
a local diffeomorphism. Is the quotient naturally diffeomorphic to the image
with its smooth structure on the smooth locus? Here smooth manifolds are
Hausdorff, second-countable, finite-dimensional real manifolds without boundary.
A local diffeomorphism is locally a smooth bijection between open neighborhoods
with smooth inverse. The answer is yes: the image is open, so the smooth locus
is the whole image, with the smooth structure restricted from Y. The quotient
carries the smooth structure transported from that image, for which the quotient
projection is a local diffeomorphism. The required diffeomorphism sends the
class of each x to f x. This part retains the continuity and finite-fiber
hypotheses and uses compact-preimage properness, so it also covers the
universally closed convention.
-/

namespace OMA.S_mo_507075

open scoped ContDiff Manifold

theorem main :
    (∀ (X : Type*) (Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
      (f : X → Y),
      Continuous f → IsProperMap f →
      (∀ y : Y, Set.Finite (f ⁻¹' {y})) →
      Nonempty (Homeomorph (Quotient (Setoid.ker f)) ↥(Set.range f))) ∧
    (¬ (∀ (X : Type*) (Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
      (f : X → Y),
      Continuous f →
      (∀ K : Set Y, IsCompact K → IsCompact (f ⁻¹' K)) →
      (∀ y : Y, Set.Finite (f ⁻¹' {y})) →
      Nonempty (Homeomorph (Quotient (Setoid.ker f)) ↥(Set.range f)))) ∧
    (∀ (m n : ℕ) (X : Type*) (Y : Type*)
      [TopologicalSpace X] [TopologicalSpace Y]
      [T2Space X] [T2Space Y]
      [SecondCountableTopology X] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      [IsManifold (𝓡 m) ∞ X] [IsManifold (𝓡 n) ∞ Y]
      (f : X → Y),
      Continuous f →
      (∀ K : Set Y, IsCompact K → IsCompact (f ⁻¹' K)) →
      (∀ y : Y, Set.Finite (f ⁻¹' {y})) →
      IsLocalDiffeomorph (𝓡 m) (𝓡 n) ∞ f →
      ∃ hU : IsOpen (Set.range f),
        let U : TopologicalSpace.Opens Y := ⟨Set.range f, hU⟩
        ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin n)) (Quotient (Setoid.ker f)),
          letI := c
          ∃ hc : IsManifold (𝓡 n) ∞ (Quotient (Setoid.ker f)),
            letI := hc
            IsLocalDiffeomorph (𝓡 m) (𝓡 n) ∞ (Quotient.mk (Setoid.ker f)) ∧
              ∃ e : Diffeomorph (𝓡 n) (𝓡 n) (Quotient (Setoid.ker f)) ↥U ∞,
                ∀ x : X, (e (Quotient.mk (Setoid.ker f) x)).val = f x) := by
  sorry

end OMA.S_mo_507075
