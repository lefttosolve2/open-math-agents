import OMAReductions.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1
import Mathlib

/-!
Reduction of `opg-cycle-double-covers-containing-predefined-2-regular-subgraphs.R1.H2` (`2`-connected
cubic graphs of even order `≥ 6` with a nonempty predefined `2`-regular subgraph `S`) by proving the
handshaking relation `3 * Fintype.card V = 2 * G.edgeFinset.card` (hence `9 ≤ G.edgeFinset.card`),
then splitting the smallest order `Fintype.card V = 6` (`H1`) from `8 ≤ Fintype.card V` (`H2`).
-/

namespace OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H2_R2

open OMA.S_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs

private lemma cubic_edge_count {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) :
    3 * Fintype.card V = 2 * G.edgeFinset.card := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    rw [Finset.sum_congr rfl (fun v _ => hreg v), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  omega

/-- Smallest remaining even order `|V| = 6` (`|E| = 9`) for `2`-connected cubic graphs with a
nonempty predefined `2`-regular subgraph. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = 6 →
    G.edgeFinset.card = 9 →
    IsKConnected G 2 →
    G.IsRegularOfDegree 3 →
    ∀ S : G.Subgraph, S.edgeSet.Nonempty → IsTwoRegular S →
      (G.deleteEdges S.edgeSet).Connected →
      ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
        (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
        ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞

/-- Higher even orders `8 ≤ |V|` (`3 * |V| = 2 * |E|`, `12 ≤ |E|`) for `2`-connected cubic graphs
with a nonempty predefined `2`-regular subgraph. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    8 ≤ Fintype.card V →
    Even (Fintype.card V) →
    3 * Fintype.card V = 2 * G.edgeFinset.card →
    IsKConnected G 2 →
    G.IsRegularOfDegree 3 →
    ∀ S : G.Subgraph, S.edgeSet.Nonempty → IsTwoRegular S →
      (G.deleteEdges S.edgeSet).Connected →
      ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
        (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
        ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞

theorem main : H1 → H2 →
    OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1.H2 := by
  intro h1 h2 V _ G _ h6 heven hconn hreg S hSne hS2 hdel
  have hedge := cubic_edge_count G hreg
  by_cases hV6 : Fintype.card V = 6
  · exact h1 V G hV6 (by omega) hconn hreg S hSne hS2 hdel
  · have hV8 : 8 ≤ Fintype.card V := by
      obtain ⟨k, hk⟩ := heven
      omega
    exact h2 V G hV8 heven hedge hconn hreg S hSne hS2 hdel

end OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H2_R2
