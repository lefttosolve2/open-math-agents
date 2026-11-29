import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1

/-!
Splits the triangle-free five-cycle leaf by whether its girth is at least five or exactly four.
The girth-at-least-five case is proved in the accompanying submission.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1

/-- The girth-at-least-five subcase is vacuous. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 3 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.IsBipartite → G.CliqueFree 3 →
    (∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) →
    5 ≤ G.girth → ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

/-- The remaining girth-four subcase. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 3 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.IsBipartite → G.CliqueFree 3 →
    (∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) →
    G.girth = 4 → ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1.H1 := by
  classical
  intro hfive hfour V _ _ G hG hGc hk halpha ht hscatter hbi htri h5
  by_cases hg5 : 5 ≤ G.girth
  · exact hfive G hG hGc hk halpha ht hscatter hbi htri h5 hg5
  · have hcyc : ¬ G.IsAcyclic := by
      intro h
      obtain ⟨a, p, hp, hlen⟩ := h5
      exact h p hp
    have hg3 : 3 ≤ G.girth := G.three_le_girth hcyc
    have hne3 : G.girth ≠ 3 := by
      intro he
      obtain ⟨v, p, hp, hlen⟩ := G.exists_girth_eq_length.mpr hcyc
      obtain ⟨s, hs⟩ := (is3Clique_iff_exists_cycle_length_three).mpr
        ⟨v, p, hp, hlen.symm.trans he⟩
      exact htri s hs
    have hg4 : 4 ≤ G.girth := by omega
    have hle5 : G.girth ≤ 5 := by
      obtain ⟨a, p, hp, hlen⟩ := h5
      simpa [hlen] using G.girth_le_length hp
    have hg4eq : G.girth = 4 := by omega
    exact hfour G hG hGc hk halpha ht hscatter hbi htri h5 hg4eq

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1
