import Mathlib

/-!
# Is there a star Lindelöf topological group which is not star countable?

Source: https://mathoverflow.net/questions/271098 (Paul, CC BY-SA 3.0).
Credit: @jeremyfo

The source: a topological space `X` is said to be star countable if whenever `𝒰` is an open
cover of `X`, there is a countable subspace `K` of `X` such that `X = St(K, 𝒰)`. It is said to
be star Lindelöf if whenever `𝒰` is an open cover of `X`, there is a Lindelöf subspace `K` of
`X` such that `X = St(K, 𝒰)`. Is there a star Lindelöf topological group which is not star
countable?

`main` states that such a group exists, as the question is asked. A negative answer is a proof
of the negation of `main`.

Reading choices, where the source leaves something implicit:
* `St(K, 𝒰)` is the star of `K` with respect to `𝒰`: the union of the members of `𝒰` which
  meet `K`.
* No separation axiom is assumed for the group, as none is stated.
* The group is taken in `Type`.
-/

namespace OMA.S_mo_271098

universe u

/-- The star `St(K, 𝒰)`: the union of the members of `𝒰` which meet `K`. -/
def star {X : Type u} (K : Set X) (𝒰 : Set (Set X)) : Set X :=
  ⋃₀ {U ∈ 𝒰 | (U ∩ K).Nonempty}

/-- Star countable: for every open cover `𝒰` there is a countable `K` with `St(K, 𝒰) = X`. -/
def StarCountable (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
    ∃ K : Set X, K.Countable ∧ star K 𝒰 = Set.univ

/-- Star Lindelöf: for every open cover `𝒰` there is a Lindelöf `K` with `St(K, 𝒰) = X`. -/
def StarLindelof (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
    ∃ K : Set X, IsLindelof K ∧ star K 𝒰 = Set.univ

theorem main :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ StarLindelof G ∧ ¬ StarCountable G := by
  sorry

end OMA.S_mo_271098
