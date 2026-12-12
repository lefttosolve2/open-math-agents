import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3
import Mathlib

/-!
Reduction of `LinearArboricityConjecture.linear_arboricity_conjecture.R3.H2` (finite simple graphs
containing a cycle) by proving unconditionally that any non-acyclic finite simple graph satisfies
`3 ≤ Fintype.card V` and `2 ≤ G.maxDegree`, then splitting `G.maxDegree = 2` (`H1`) from
`3 ≤ G.maxDegree` (`H2`).
-/

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1

open LinearArboricityConjecture SimpleGraph
open scoped Classical

private lemma card_and_maxDegree_of_not_acyclic {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hnc : ¬ G.IsAcyclic) :
    3 ≤ Fintype.card V ∧ 2 ≤ G.maxDegree := by
  unfold SimpleGraph.IsAcyclic at hnc
  push Not at hnc
  obtain ⟨v, c, hc⟩ := hnc
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | @cons _ u _ hvu p =>
    cases p with
    | nil =>
      simp only [Walk.length_cons, Walk.length_nil] at hlen3
      omega
    | @cons _ w _ huw q =>
      cases q with
      | nil =>
        simp only [Walk.length_cons, Walk.length_nil] at hlen3
        omega
      | @cons _ z _ hwz r =>
        have hnodup : (u :: w :: z :: r.support.tail).Nodup := by
          simpa [Walk.support_cons] using hc.support_nodup
        have hv_mem : v ∈ z :: r.support.tail := by
          have hmem : v ∈ r.support := r.end_mem_support
          rw [← Walk.cons_tail_support] at hmem
          exact hmem
        have hvu_ne : v ≠ u := G.ne_of_adj hvu
        have huw_ne : u ≠ w := G.ne_of_adj huw
        have hwv_ne : w ≠ v := by
          intro hEq
          have hw_not : w ∉ z :: r.support.tail := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
          exact hw_not (hEq ▸ hv_mem)
        have hcard3 : 3 ≤ Fintype.card V := by
          have h3 : ({v, u, w} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair huw_ne]
            simp [hvu_ne, hwv_ne.symm]
          have hle := Finset.card_le_univ ({v, u, w} : Finset V)
          omega
        have hdeg2 : 2 ≤ G.degree u := by
          have hsub : ({v, w} : Finset V) ⊆ G.neighborFinset u := by
            intro x hx
            rw [G.mem_neighborFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvu.symm
            · exact huw
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair hwv_ne.symm, G.card_neighborFinset_eq_degree] at hle
          exact hle
        exact ⟨hcard3, le_trans hdeg2 (G.degree_le_maxDegree u)⟩

/-- Cyclic graphs of maximum degree `2` (`3 ≤ |V|`). -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ G.IsAcyclic → 3 ≤ Fintype.card V → G.maxDegree = 2 →
      linearArboricity G ≤ (G.maxDegree + 2) / 2

/-- Cyclic graphs of maximum degree at least `3` (`3 ≤ |V|`). -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ G.IsAcyclic → 3 ≤ Fintype.card V → 3 ≤ G.maxDegree →
      linearArboricity G ≤ (G.maxDegree + 2) / 2

theorem main : H1 → H2 →
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3.H2 := by
  intro h1 h2 V _ G _ hnc
  obtain ⟨hV3, hΔ2⟩ := card_and_maxDegree_of_not_acyclic G hnc
  by_cases h2Δ : G.maxDegree = 2
  · exact h1 G hnc hV3 h2Δ
  · exact h2 G hnc hV3 (by omega)

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1
