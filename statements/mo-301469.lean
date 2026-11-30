import Mathlib

/-!
# Flabbiness of the sheaf of a differential structure

MathOverflow question 301469 asks, among other properties, whether the
associated sheaf is flabby.
https://mathoverflow.net/questions/301469/is-the-sheaf-associated-to-a-differential-structure-of-a-specific-type

Sections on an open set locally agree with members of the differential
structure. Flabbiness would imply that every such section extends globally.
-/

namespace OMA.S_mo_301469

open Set
open scoped ContDiff

abbrev topologyOf {X : Type} (D : Set (X → ℝ)) : TopologicalSpace X :=
  ⨅ g : D, TopologicalSpace.induced g.val inferInstance

def IsSection {X : Type} [TopologicalSpace X] (D : Set (X → ℝ))
    (U : Set X) (f : U → ℝ) : Prop :=
  ∀ x : U, ∃ V : Set X, IsOpen V ∧ x.val ∈ V ∧ V ⊆ U ∧
    ∃ g ∈ D, ∀ y : U, y.val ∈ V → f y = g y.val

theorem main :
    ∀ (X : Type) [t : TopologicalSpace X] [LocallyCompactSpace X]
      [SecondCountableTopology X] [T2Space X] (D : Set (X → ℝ)),
      topologyOf D = t →
      (∀ (n : ℕ) (g : (Fin n → ℝ) → ℝ) (u : Fin n → X → ℝ),
        ContDiff ℝ ∞ g → (∀ i, u i ∈ D) → (fun x ↦ g (fun i ↦ u i x)) ∈ D) →
      (∀ f : X → ℝ, IsSection D univ (fun x ↦ f x.val) → f ∈ D) →
      ∀ (U : Set X), IsOpen U → ∀ f : U → ℝ, IsSection D U f →
        ∃ g ∈ D, ∀ x : U, f x = g x.val := by
  sorry

end OMA.S_mo_301469
