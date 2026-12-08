import Mathlib

/-!
# A twisted self-dual subgroup lattice

Source: https://mathoverflow.net/questions/177767
Credit: @SirMacke

The source: a lattice `(X, ≤)` is *twisted self-dual* iff it is self-dual but there is no
self-duality `f : X → X` with `f ∘ f = 1_X`. Is there any group whose lattice of all subgroups
is twisted self-dual?

A self-duality of `X` is an order-reversing bijection `X → X` whose inverse is also
order-reversing, i.e. an order isomorphism `X ≃o Xᵒᵈ`. For such `f`, the composite `f ∘ f`
is the map `x ↦ ofDual (f (ofDual (f x)))`. The question asks for any group (finite or not),
so `G` ranges over all groups.
-/

namespace OMA.S_mo_177767

/-- A partial order `X` is twisted self-dual: it admits a self-duality (an order isomorphism
onto its order dual), but no self-duality `f` satisfies `f ∘ f = id`. -/
def TwistedSelfDual (X : Type*) [PartialOrder X] : Prop :=
  Nonempty (X ≃o Xᵒᵈ) ∧
    ∀ f : X ≃o Xᵒᵈ, ¬ ∀ x : X, OrderDual.ofDual (f (OrderDual.ofDual (f x))) = x

/-- Is there a group whose subgroup lattice is twisted self-dual? (stated as: there is one) -/
theorem main : ∃ (G : Type) (_ : Group G), TwistedSelfDual (Subgroup G) := by
  sorry

end OMA.S_mo_177767
