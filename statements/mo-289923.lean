import Mathlib

/-!
# Representations theory of Groups with compact quotient

Source: https://mathoverflow.net/questions/289923
Credit: @SirMacke

Question: let `G` be a locally profinite group and `H` a closed normal subgroup of `G` with
`G/H` profinite. If `ρ` is an irreducible smooth representation of `G`, is the restriction of
`ρ` to `H` completely reducible (as in Clifford theory)?

Conventions (standard ones; the source does not spell them out):
* locally profinite group: a Hausdorff, locally compact, totally disconnected topological group;
* `G/H` profinite: the quotient group `G ⧸ H`, with the quotient topology, is compact,
  Hausdorff and totally disconnected;
* representations are on complex vector spaces (of any dimension), as usual for smooth
  representations of locally profinite groups;
* smooth: the stabilizer of every vector contains an open subgroup;
* irreducible: `V ≠ 0` and the only `G`-invariant subspaces are `0` and `V`;
* completely reducible restriction: every `H`-invariant subspace has an `H`-invariant
  complement (equivalently, `V` is a direct sum of irreducible `H`-representations).

The statement asserts the positive answer to the question.
-/

namespace OMA.S_mo_289923

/-- `ρ` is smooth: every vector is fixed by an open subgroup. -/
def IsSmooth {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∀ v : V, ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ g ∈ U, ρ g v = v

/-- A subspace `W` is invariant under the elements of the subgroup `S`. -/
def IsInvariant {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (S : Subgroup G) (W : Submodule ℂ V) : Prop :=
  ∀ g ∈ S, ∀ v ∈ W, ρ g v ∈ W

/-- `ρ` is irreducible: `V` is nonzero and has no `G`-invariant subspaces besides `0` and `V`. -/
def IsIrreducible {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V, IsInvariant ρ ⊤ W → W = ⊥ ∨ W = ⊤

/-- The restriction of `ρ` to `S` is completely reducible: every `S`-invariant subspace has an
`S`-invariant complement. -/
def IsCompletelyReducibleOn {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (S : Subgroup G) : Prop :=
  ∀ W : Submodule ℂ V, IsInvariant ρ S W →
    ∃ W' : Submodule ℂ V, IsInvariant ρ S W' ∧ IsCompl W W'

theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      (H : Subgroup G) [H.Normal], IsClosed (H : Set G) →
      CompactSpace (G ⧸ H) → T2Space (G ⧸ H) → TotallyDisconnectedSpace (G ⧸ H) →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V),
        IsSmooth ρ → IsIrreducible ρ → IsCompletelyReducibleOn ρ H := by
  sorry

end OMA.S_mo_289923
