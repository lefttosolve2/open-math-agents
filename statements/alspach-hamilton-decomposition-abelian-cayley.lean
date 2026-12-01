import Mathlib

/-!
# Alspach's conjecture on Hamilton decompositions of abelian Cayley graphs

Source: https://arxiv.org/abs/1709.09463
Credit: @tushargupta-hy
-/

namespace OMA.S_alspach_hamilton_decomposition_abelian_cayley

open scoped Classical

theorem main : ∀ (A : Type*) [AddCommGroup A] [Fintype A] (S : Set A) (k : ℕ),
    let G := SimpleGraph.addCayley S
    G.Connected → G.IsRegularOfDegree (2 * k) →
      ∃ (v : Fin k → A) (C : (i : Fin k) → G.Walk (v i) (v i)),
        (∀ i, (C i).IsHamiltonianCycle) ∧
        ∀ e ∈ G.edgeSet, ∃! i : Fin k, e ∈ (C i).edgeSet := by
  sorry

end OMA.S_alspach_hamilton_decomposition_abelian_cayley
