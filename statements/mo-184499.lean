import Mathlib

/-! # MathOverflow 184499: the subobject of Hom(ω(X), X) containing the identity
Question taken: the first part of the post (is Hom(ω(X),X) equal to the dual of V tensor V) is a
matter of unwinding definitions. The first precise claim to decide is: if X = (V, ρ) is irreducible,
is every subrepresentation P of the dual of V tensor V, with g acting on the second factor only,
which contains id_V, automatically the whole space?

Reading taken: k is an arbitrary field (as in the post and in Deligne–Milne), V is finite
dimensional over k. The dual of V tensor V is identified with End_k(V), so the action on the second
factor is post-composition f ↦ ρ(g) ∘ f. The group is taken to be an abstract group acting linearly
(representations of constant group schemes, and of the algebraic hull of an abstract group).
Irreducible means: V is nonzero and its only invariant subspaces are 0 and V (irreducibility over k,
not absolute irreducibility, since the post does not assume the latter).
-/

namespace OMA.S_mo_184499

def IsIrred {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule k V, (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

theorem main : ∀ (k : Type) [Field k] (G : Type) [Group G] (V : Type) [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (ρ : Representation k G V), IsIrred ρ →
    ∀ P : Submodule k (V →ₗ[k] V), (∀ g : G, ∀ f ∈ P, ρ g ∘ₗ f ∈ P) →
      LinearMap.id ∈ P → P = ⊤ := by
  sorry

end OMA.S_mo_184499
