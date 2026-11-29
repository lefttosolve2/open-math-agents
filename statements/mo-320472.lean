import Mathlib

/-!
# Countable network vs countable Borel network

Source: https://mathoverflow.net/questions/320472
Credit: @zarnab222-dev

A family N of subsets of a topological space X is a network if for any open set U and point x in U there is a set
of N containing x and contained in U; it is a Borel network if moreover all its sets are Borel. The question asks:
Is there a (desirably Hausdorff) topological space X that has a countable network but does not have a countable
Borel network? This states the affirmative answer to the existence question (the Hausdorff wish is not part of the
statement): there is a topological space with a countable network and without a countable Borel network.
The space is quantified together with its topology; Borel sets are the measurable sets of borel X for that
topology, and countability is Set.Countable of the family of sets.
-/

namespace OMA.S_mo_320472

/-- `𝒩` is a network for the topology `t`. -/
def IsNetwork {X : Type} (t : TopologicalSpace X) (𝒩 : Set (Set X)) : Prop :=
  ∀ U : Set X, @IsOpen X t U → ∀ x ∈ U, ∃ N ∈ 𝒩, x ∈ N ∧ N ⊆ U

theorem main : ∃ (X : Type) (t : TopologicalSpace X),
    (∃ 𝒩 : Set (Set X), 𝒩.Countable ∧ IsNetwork t 𝒩) ∧
    ¬ ∃ 𝒩 : Set (Set X), 𝒩.Countable ∧ IsNetwork t 𝒩 ∧ ∀ N ∈ 𝒩, @MeasurableSet X (@borel X t) N := by
  sorry

end OMA.S_mo_320472
