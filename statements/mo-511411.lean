import Mathlib

/-!
# Does a transitive group action on an infinite locally finite graph have to move most points?

Source: https://mathoverflow.net/questions/511411
Credit: @bufoproover

Let G be an infinite, connected, vertex-transitive simple graph in which every
vertex has finitely many neighbors. Write d_G for the shortest-path distance,
measured in edges. For a positive integer L, a set Z of vertices is maximal
L-independent if any two distinct members have distance at least L and no
proper superset of Z has this property.

Does the automorphism group of G have a subgroup Γ that acts transitively on
the vertices and admits a positive real constant c with the following property?
For every positive integer L, every maximal L-independent set Z, every γ in Γ,
and every vertex x with γ x ≠ x, there is a vertex z in Z with
d_G(x, z) < c L and γ z ≠ z.

The same c must work for all L, Z, γ, and x for the chosen graph and subgroup.
The subgroup need not be the full automorphism group. The condition concerns
moving a member of Z, not whether γ preserves Z as a set.
-/

namespace OMA.S_mo_511411

def IsMaximalLIndependent {V : Type*} (G : SimpleGraph V) (L : ℕ) (Z : Set V) : Prop :=
  Maximal (fun S : Set V => S.Pairwise (fun a b => L ≤ G.dist a b)) Z

theorem main :
    ∀ {V : Type*} [Infinite V] (G : SimpleGraph V),
      G.Connected →
      (∀ v : V, (G.neighborSet v).Finite) →
      MulAction.IsPretransitive (SimpleGraph.Iso G G) V →
      ∃ Γ : Subgroup (SimpleGraph.Iso G G),
        MulAction.IsPretransitive ↥Γ V ∧
        ∃ c : ℝ, 0 < c ∧
          ∀ (L : ℕ), 0 < L →
            ∀ Z : Set V, IsMaximalLIndependent G L Z →
              ∀ (γ : ↥Γ) (x : V), γ • x ≠ x →
                ∃ z ∈ Z, (G.dist x z : ℝ) < c * (L : ℝ) ∧ γ • z ≠ z := by
  sorry

end OMA.S_mo_511411
