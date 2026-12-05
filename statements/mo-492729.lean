import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Immersion

/-!
# Smooth maps determined by their full Taylor series for a linear Lie subgroup

Source https://mathoverflow.net/questions/492729
Credit @deepqntm

This states the existence question about the middle class in the post. A
connected linear Lie subgroup is given by an injective homomorphism from a
connected finite-dimensional real Lie group whose action in the space of
continuous linear endomorphisms is a smooth immersion.

Maps are smooth on a connected open domain in real Euclidean space and their
derivatives belong to the image of the subgroup everywhere on that domain.
The common codomain is the ambient Euclidean space, which also accommodates any
open target containing the images. Agreement of jets includes order zero, so it
includes the map value. The full jet at any point must determine the map on its
whole domain. For each finite order, there must be a domain and point where
distinct maps have the same jet through that order.

The excluded complex general linear groups are the full groups of invertible
real-linear maps commuting with a complex structure. This excludes every change
of real coordinates of the usual embedding of $\mathrm{GL}_m(\mathbb C)$.
-/

namespace OMA.S_mo_492729

open scoped ContDiff Manifold

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Endomorphism (n : ℕ) := Space n →L[ℝ] Space n

structure LinearLieSubgroup (n : ℕ) where
  dim : ℕ
  carrier : Type
  [group : Group carrier]
  [topology : TopologicalSpace carrier]
  [hausdorff : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  [charted : ChartedSpace (Space dim) carrier]
  [manifold : IsManifold (𝓘(ℝ, Space dim)) ∞ carrier]
  [lieGroup : LieGroup (𝓘(ℝ, Space dim)) ∞ carrier]
  connected : ConnectedSpace carrier
  representation : carrier →* (Space n ≃L[ℝ] Space n)
  faithful : Function.Injective representation
  immersion :
    Manifold.IsImmersion (𝓘(ℝ, Space dim)) (𝓘(ℝ, Endomorphism n)) ∞
      (fun a : carrier ↦ (representation a).toContinuousLinearMap)

def differentials {n : ℕ} (G : LinearLieSubgroup n) : Set (Endomorphism n) :=
  Set.range fun a : G.carrier ↦ (G.representation a).toContinuousLinearMap

def IsComplexGeneralLinear {n : ℕ} (S : Set (Endomorphism n)) : Prop :=
  ∃ J : Endomorphism n, J.comp J = -ContinuousLinearMap.id ℝ (Space n) ∧
    S = {A | (∃ e : Space n ≃L[ℝ] Space n, e.toContinuousLinearMap = A) ∧ J.comp A = A.comp J}

def HasDifferentialsIn {n : ℕ} (S : Set (Endomorphism n)) (U : Set (Space n))
    (f : Space n → Space n) : Prop :=
  ContDiffOn ℝ ∞ f U ∧ ∀ x ∈ U, fderivWithin ℝ f U x ∈ S

def DeterminedByJets {n : ℕ} (S : Set (Endomorphism n)) (orders : Set ℕ) : Prop :=
  ∀ (U : Set (Space n)), IsOpen U → IsConnected U →
    ∀ x ∈ U, ∀ f g : Space n → Space n,
      HasDifferentialsIn S U f → HasDifferentialsIn S U g →
      (∀ j ∈ orders, iteratedFDerivWithin ℝ j f U x = iteratedFDerivWithin ℝ j g U x) →
      Set.EqOn f g U

theorem main :
    ∃ (n : ℕ) (G : LinearLieSubgroup n), 0 < n ∧
      ¬ IsComplexGeneralLinear (differentials G) ∧
      DeterminedByJets (differentials G) Set.univ ∧
      ∀ k : ℕ, ¬ DeterminedByJets (differentials G) (Set.Iic k) := by
  sorry

end OMA.S_mo_492729
