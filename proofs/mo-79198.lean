import OMAStatements.S_mo_79198
import Mathlib

open SimpleGraph

lemma OMA.aux_edgeDistance_of_mem {V : Type} (T : SimpleGraph V) (e : Sym2 V)
    (he : e ∈ T.edgeSet) : OMA.S_mo_79198.edgeDistance T e = 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [OMA.S_mo_79198.edgeDistance, Sym2.lift_mk]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr he

lemma OMA.aux_girth_le {V : Type} (G T : SimpleGraph V) (hTG : T ≤ G) (hT : T.IsTree)
    (e : Sym2 V) (he : e ∈ G.edgeSet) (he' : e ∉ T.edgeSet) :
    G.girth - 1 ≤ OMA.S_mo_79198.edgeDistance T e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [OMA.S_mo_79198.edgeDistance, Sym2.lift_mk]
    have hadj : G.Adj u v := he
    obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist u v
    have hc : (Walk.cons hadj.symm (p.mapLe hTG)).IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨hp.mapLe hTG, ?_⟩
      rw [Walk.edges_mapLe_eq_edges]
      intro hmem
      apply he'
      have h1 := Walk.edges_subset_edgeSet p hmem
      rw [Sym2.eq_swap]
      exact h1
    have h2 := girth_le_length hc
    simp only [Walk.length_cons, Walk.length_mapLe] at h2
    omega

theorem OMA.solution : type_of% @OMA.S_mo_79198.main := by
  intro V _ G hG
  classical
  have key : ∀ T : SimpleGraph V, T ≤ G → T.IsTree → ∀ (inst : Fintype G.edgeSet),
      (Fintype.card V - 1) + (G.girth - 1) * (Nat.card G.edgeSet - (Fintype.card V - 1)) ≤
        ∑ e ∈ @SimpleGraph.edgeFinset V G inst, OMA.S_mo_79198.edgeDistance T e := by
    intro T hTG hT inst
    have hcardT : T.edgeFinset.card = Fintype.card V - 1 := by
      have := hT.card_edgeFinset
      omega
    have hcardG : G.edgeFinset.card = Nat.card G.edgeSet := by
      rw [Nat.card_eq_fintype_card, edgeFinset_card]
    have hsub : T.edgeFinset ⊆ G.edgeFinset := by
      intro e he
      simp only [mem_edgeFinset] at he ⊢
      exact edgeSet_mono hTG he
    rw [← Finset.sum_sdiff hsub]
    have h1 : ∑ e ∈ T.edgeFinset, OMA.S_mo_79198.edgeDistance T e = T.edgeFinset.card := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro e he
      exact OMA.aux_edgeDistance_of_mem T e (by simpa using he)
    have h2 : (G.edgeFinset \ T.edgeFinset).card * (G.girth - 1) ≤
        ∑ e ∈ G.edgeFinset \ T.edgeFinset, OMA.S_mo_79198.edgeDistance T e := by
      rw [← smul_eq_mul]
      apply Finset.card_nsmul_le_sum
      intro e he
      simp only [Finset.mem_sdiff, mem_edgeFinset] at he
      exact OMA.aux_girth_le G T hTG hT e he.1 he.2
    have h3 : (G.edgeFinset \ T.edgeFinset).card = G.edgeFinset.card - T.edgeFinset.card :=
      Finset.card_sdiff_of_subset hsub
    rw [h1, hcardT]
    rw [h3, hcardG, hcardT, mul_comm] at h2
    omega
  unfold OMA.S_mo_79198.minStretch
  apply le_csInf
  · obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    exact ⟨_, T, hTG, hT, rfl⟩
  · rintro s ⟨T, hTG, hT, rfl⟩
    exact key T hTG hT _
