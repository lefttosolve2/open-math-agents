import Mathlib

/-!
# Free sequences and the cardinality of a topological space

Source: https://mathoverflow.net/questions/397945
Credit: @sturdy4days

Spadaro asks whether the Lindelöf degree can be omitted from the cardinal
bound for regular Hausdorff spaces. The pseudocharacter uses intersections
of open sets. The two parts of a free sequence have disjoint closures at
each cut, with the cut point on the tail side.
-/

namespace OMA.S_mo_397945

universe u

open Set

/-- The supremum of the cardinal lengths of free sequences in the space. -/
noncomputable def freeSequenceNumber (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sSup {κ : Cardinal.{u} | ∃ f : κ.ord.ToType → X, ∀ i : κ.ord.ToType,
    Disjoint (closure (f '' Iio i)) (closure (f '' Ici i))}

/-- Least cardinal bounding the size of an open family isolating any given point. -/
noncomputable def pseudocharacter (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∀ x : X, ∃ U : Set (Set X),
    Cardinal.mk U ≤ κ ∧ (∀ V ∈ U, IsOpen V) ∧ ⋂₀ U = {x}}

theorem main : ∀ (X : Type u) [TopologicalSpace X] [T3Space X],
    Cardinal.mk X ≤ (2 : Cardinal.{u}) ^ (freeSequenceNumber X * pseudocharacter X) := by
  sorry

end OMA.S_mo_397945
