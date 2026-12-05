import OMAStatements.S_mo_79198
import Mathlib

namespace OMA.S_mo_79198

open SimpleGraph

lemma g_cycle {V : Type} {G T : SimpleGraph V} (hle : T ≤ G) (hT : T.IsTree) {u v : V}
    (hG : G.Adj u v) (hnT : ¬ T.Adj u v) : G.girth ≤ T.dist u v + 1 := by
  obtain ⟨p, hp⟩ := (hT.1.preconnected v u).exists_walk_length_eq_dist
  have hpath : p.IsPath := Walk.isPath_of_length_eq_dist p hp
  set q := p.mapLe hle with hq
  have hqpath : q.IsPath := (Walk.isPath_mapLe hle).2 hpath
  have hnot : s(u, v) ∉ q.edges := by
    intro hmem
    have : s(u, v) ∈ p.edges := by
      simpa [hq, Walk.mapLe, Walk.edges_map] using hmem
    exact hnT (p.edges_subset_edgeSet this)
  have hcyc : (Walk.cons hG q).IsCycle := (Walk.cons_isCycle_iff q hG).2 ⟨hqpath, hnot⟩
  have := girth_le_length hcyc
  rw [Walk.length_cons, hq, Walk.length_mapLe, hp, dist_comm] at this
  exact this

lemma g_sum {V : Type} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (T : SimpleGraph V)
    (hle : T ≤ G) (hT : T.IsTree) :
    (Fintype.card V - 1) + (G.girth - 1) * (G.edgeFinset.card - (Fintype.card V - 1)) ≤
      ∑ e ∈ G.edgeFinset, edgeDistance T e := by
  classical
  have hS : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [mem_edgeFinset] at he ⊢
    exact edgeSet_mono hle he
  have hcardT : T.edgeFinset.card = Fintype.card V - 1 := by
    have := hT.card_edgeFinset; omega
  rw [← Finset.sum_sdiff hS]
  have h1 : ∑ e ∈ T.edgeFinset, edgeDistance T e = T.edgeFinset.card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl (fun e he => ?_)
    induction e using Sym2.ind with
    | h u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      simp [edgeDistance, dist_eq_one_iff_adj.2 he]
  have h2 : (G.girth - 1) * (G.edgeFinset \ T.edgeFinset).card ≤
      ∑ e ∈ G.edgeFinset \ T.edgeFinset, edgeDistance T e := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun e he => ?_)
    induction e using Sym2.ind with
    | h u v =>
      rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset, mem_edgeSet, mem_edgeSet] at he
      have := g_cycle hle hT he.1 he.2
      simp only [edgeDistance, Sym2.lift_mk]
      omega
  rw [Finset.card_sdiff_of_subset hS, hcardT] at h2
  rw [h1, hcardT]
  omega

theorem g_main : ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
    (Fintype.card V - 1) +
      (G.girth - 1) * (Nat.card G.edgeSet - (Fintype.card V - 1)) ≤ minStretch G := by
  intro V _ G hG
  classical
  letI := Fintype.ofFinite G.edgeSet
  unfold minStretch
  obtain ⟨T, hle, hT⟩ := hG.exists_isTree_le
  have hcard : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, edgeFinset_card]
  rw [hcard]
  apply le_csInf
  · exact ⟨_, T, hle, hT, rfl⟩
  · rintro s ⟨T', hle', hT', rfl⟩
    exact g_sum G T' hle' hT'

end OMA.S_mo_79198

theorem OMA.solution : type_of% @OMA.S_mo_79198.main := by
  exact OMA.S_mo_79198.g_main
