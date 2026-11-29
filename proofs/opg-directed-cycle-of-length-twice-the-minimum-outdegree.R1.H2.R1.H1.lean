import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1

-- Step opg-directed-cycle-of-length-twice-the-minimum-outdegree.R1.H2.R1.H1: hypothesis H1 of reduction opg-directed-cycle-of-length-twice-the-minimum-outdegree.R1.H2.R1
-- Credit: @coolab342
--
-- Thomasse's conjecture for oriented graphs, case k <= 1.
-- For k = 0 a single vertex is a path of length 0 (Fin 1 has one element).
-- For k = 1 every vertex has an out-neighbour, so from any vertex v0 follow two
-- out-arcs v0 -> v1 -> v2.  The three vertices are distinct: an oriented graph has no
-- loops and no 2-cycles, so v0, v1, v2 are pairwise different.  Hence they form an
-- injective sequence with two consecutive arcs, i.e. a directed path of length 2 = 2 * 1.

namespace OMA.Thommasse

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- A vertex of positive outdegree has an out-neighbour. -/
private lemma exists_out {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] {v : V}
    (h : 1 ≤ outdegree G v) : ∃ w, G.Adj v w := by
  have hpos : 0 < (Finset.univ.filter (fun w => G.Adj v w)).card := by
    have h' := h
    unfold outdegree at h'
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  exact ⟨w, (Finset.mem_filter.mp hw).2⟩

theorem step :
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : Nat),
      IsOriented G → (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
      (∀ v, k ≤ outdegree G v) → k ≤ 1 → HasDirectedPathOfLength G (2 * k) := by
  intro V _ _ G _ k hO hne hk hk1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
  · refine ⟨fun _ => Classical.arbitrary V, ?_, ?_⟩
    · intro a b _
      exact Fin.ext (by omega)
    · intro i
      exact i.elim0
  · obtain ⟨v0⟩ := ‹Nonempty V›
    obtain ⟨v1, hv1⟩ := exists_out G (hk v0)
    obtain ⟨v2, hv2⟩ := exists_out G (hk v1)
    have h01 : v0 ≠ v1 := by
      intro h
      exact hO v1 v1 (h ▸ hv1) (h ▸ hv1)
    have h12 : v1 ≠ v2 := by
      intro h
      exact hO v2 v2 (h ▸ hv2) (h ▸ hv2)
    have h02 : v0 ≠ v2 := by
      intro h
      exact hO v0 v1 hv1 (h.symm ▸ hv2)
    refine ⟨fun i => ![v0, v1, v2] i, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    · intro i
      fin_cases i
      · simpa using hv1
      · simpa using hv2

end OMA.Thommasse

theorem OMA.solution :
    OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1.H1 :=
  OMA.Thommasse.step
