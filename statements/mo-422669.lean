import Mathlib

/-!
# Is a fixed subgroup of a compact Lie group cotorally included in finitely many conjugacy classes?

Source: https://mathoverflow.net/questions/422669 (N.B., 16 May 2022)
Credit: @sobrien032

Question (MathOverflow 422669). Let `G` be a compact Lie group; only closed subgroups are
considered. A subgroup `L` is a cotoral subgroup of `K ≤ G` when `L` is normal in `K` and the
quotient `K/L` is a torus, that is, a connected abelian compact Lie group. Writing `H ≤_ct K` for
this relation: if `H ≤ G` is fixed, are there only finitely many conjugacy classes of closed
subgroups `K ≤ G` such that `H ≤_ct K`?

`main` states the affirmative answer.

Conventions:
* A compact Lie group is a real finite-dimensional `C^∞` Lie group in Mathlib's sense that is
  compact, Hausdorff and second-countable. The group, the model vector space and the model space
  are types in `Type`, the universe of `Circle` and `ℝ`. `∞` is Mathlib's `C^∞` index
  (`open scoped ContDiff`), the smoothness of a Lie group. There is no connectedness hypothesis:
  the question discusses `O(2)`. Conjugacy is conjugation by elements of `G`.
* Both `H` and `K` are closed subgroups, as the question requires. `L` normal in `K` means normal
  in `K`, which does not ask `L` to be normal in `G`. The copy of `L` inside `K` is
  `L.toSubgroup.subgroupOf K.toSubgroup`, and the quotient carries the quotient topology.
* A topological group is a torus when it is isomorphic, as a topological group, to `Fin n → Circle`
  for some `n : ℕ`. This includes `n = 0`, the trivial group, which is a connected compact abelian
  Lie group of dimension `0`. By the classification of compact connected abelian Lie groups, a
  Hausdorff topological group admits the structure of a connected compact abelian Lie group exactly
  when it is of this form, and the compatible smooth structure is unique, so this is the parenthetical
  definition in the question. The quotient is not required to carry a separate Mathlib `LieGroup`
  instance: Mathlib has no general theorem that a quotient of a Lie group by a closed normal subgroup
  is a Lie group, and a continuous group isomorphism transports that unique structure.
* Finitely many conjugacy classes means a finite set of closed subgroups meets every `G`-conjugacy
  class of closed `K` with `H` cotoral in `K`.
* Dropped, as motivation rather than part of the claim: the rank-`1` checks for `S^1`, `O(2)` and
  `SO(3)`, the observation that a chain of strict cotoral inclusions has length at most the rank of
  `G`, and the request for a literature theorem.
-/

namespace OMA.S_mo_422669

open scoped ContDiff

/-- A topological group isomorphic to a finite power of the circle, including the trivial group. -/
def IsTorus (T : Type*) [Group T] [TopologicalSpace T] : Prop :=
  ∃ n : ℕ, Nonempty (T ≃ₜ* (Fin n → Circle))

/-- `L` is cotoral in `K`: `L ≤ K`, `L` is normal in `K`, and `K/L` is a torus. -/
def IsCotoral {G : Type*} [Group G] [TopologicalSpace G]
    (L K : ClosedSubgroup G) : Prop :=
  L ≤ K ∧ ∃ _hN : (L.toSubgroup.subgroupOf K.toSubgroup).Normal,
    IsTorus (↥K.toSubgroup ⧸ L.toSubgroup.subgroupOf K.toSubgroup)

/-- Conjugacy of closed subgroups by an element of the ambient group. -/
def IsConjugate {G : Type*} [Group G] [TopologicalSpace G]
    (K₁ K₂ : ClosedSubgroup G) : Prop :=
  ∃ g : G, K₁.toSubgroup.map (MulAut.conj g).toMonoidHom = K₂.toSubgroup

/-- Only finitely many conjugacy classes of closed subgroups cotorally containing `H`. -/
def FinitelyManyCotoralConjugacyClasses {G : Type*} [Group G] [TopologicalSpace G]
    (H : ClosedSubgroup G) : Prop :=
  ∃ s : Finset (ClosedSubgroup G), ∀ K : ClosedSubgroup G, IsCotoral H K →
    ∃ L ∈ s, IsConjugate K L

/-- For every compact Lie group and every closed subgroup, only finitely many conjugacy classes
of closed subgroups cotorally contain it. -/
theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G]
      (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (Mdl : Type) [TopologicalSpace Mdl] (I : ModelWithCorners ℝ E Mdl)
      [ChartedSpace Mdl G] [LieGroup I ∞ G]
      [CompactSpace G] [SecondCountableTopology G] [T2Space G],
      ∀ H : ClosedSubgroup G, FinitelyManyCotoralConjugacyClasses H := by
  sorry

end OMA.S_mo_422669
