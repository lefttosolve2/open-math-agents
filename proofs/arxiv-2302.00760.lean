import OMAStatements.S_arxiv_2302_00760
import Mathlib

namespace W298B

lemma parent_unique {V : Type} (G : SimpleGraph V) (hG : G.IsTree) (r u w1 w2 : V)
    (h1 : G.Adj u w1) (h2 : G.Adj u w2)
    (d1 : G.dist r u = G.dist r w1 + 1) (d2 : G.dist r u = G.dist r w2 + 1) : w1 = w2 := by
  classical
  obtain ⟨q, hq, hql⟩ := (hG.connected r u).exists_path_of_dist
  have key : ∀ w, G.Adj u w → G.dist r u = G.dist r w + 1 → w = q.penultimate := by
    intro w hw dw
    apply hG.isAcyclic.eq_penultimate_of_adj_end hq hw
    by_contra hns
    obtain ⟨p, hp, hpl⟩ := (hG.connected r w).exists_path_of_dist
    have hu : u ∈ p.support :=
      hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq hw.symm hns
    have h3 : G.dist r u ≤ (p.takeUntil u hu).length := SimpleGraph.dist_le _
    have h4 := p.length_takeUntil_le_length hu
    omega
  rw [key w1 h1 d1, key w2 h2 d2]

lemma step {V : Type} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ)
    (hG : G.IsTree) (hd : ∀ v, G.degree v = d) (hd1 : 1 ≤ d) (r : V) :
    ∀ n : ℕ, ∀ J : Finset V, J.card = n → J.Nonempty →
      1 + (d - 1) * n ≤ (J.biUnion (fun u => G.neighborFinset u)).card := by
  intro n
  induction n with
  | zero =>
    intro J hc hJ
    rw [Finset.card_eq_zero] at hc
    subst hc
    simp at hJ
  | succ m ih =>
    intro J hc hJ
    obtain ⟨u, huJ, hmax⟩ := Finset.exists_max_image J (G.dist r) hJ
    have hdeg : (G.neighborFinset u).card = d := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hd]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have hsub : G.neighborFinset u ⊆ J.biUnion (fun u => G.neighborFinset u) :=
        Finset.subset_biUnion_of_mem (fun u => G.neighborFinset u) huJ
      have := Finset.card_le_card hsub
      omega
    · set J' := J.erase u with hJ'
      have hc' : J'.card = m := by
        rw [Finset.card_erase_of_mem huJ, hc]; rfl
      have hne' : J'.Nonempty := by
        rw [← Finset.card_pos, hc']; exact hm
      have ih' := ih J' hc' hne'
      set C := (G.neighborFinset u).filter (fun w => G.dist r w = G.dist r u + 1) with hC
      have hCcard : d - 1 ≤ C.card := by
        have hsplit : C.card + ((G.neighborFinset u).filter
            (fun w => ¬ G.dist r w = G.dist r u + 1)).card = d := by
          rw [← hdeg, hC]
          exact Finset.card_filter_add_card_filter_not _
        have hle : ((G.neighborFinset u).filter
            (fun w => ¬ G.dist r w = G.dist r u + 1)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at ha hb
          have da := (hG.dist_eq_dist_add_one_of_adj r ha.1).resolve_right ha.2
          have db := (hG.dist_eq_dist_add_one_of_adj r hb.1).resolve_right hb.2
          exact parent_unique G hG r u a b ha.1 hb.1 da db
        omega
      have hdisj : Disjoint (J'.biUnion (fun u => G.neighborFinset u)) C := by
        rw [Finset.disjoint_left]
        intro w hw hwC
        rw [Finset.mem_biUnion] at hw
        obtain ⟨u', hu'J, hu'w⟩ := hw
        rw [hJ', Finset.mem_erase] at hu'J
        rw [hC, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hwC
        rw [SimpleGraph.mem_neighborFinset] at hu'w
        have hm' := hmax u' hu'J.2
        rcases hG.dist_eq_dist_add_one_of_adj r hu'w with e | e
        · omega
        · have := parent_unique G hG r w u u' hwC.1.symm hu'w.symm (by omega) e
          exact hu'J.1 this.symm
      have hsub : J'.biUnion (fun u => G.neighborFinset u) ∪ C ⊆
          J.biUnion (fun u => G.neighborFinset u) := by
        intro w hw
        rw [Finset.mem_union] at hw
        rw [Finset.mem_biUnion]
        rcases hw with hw | hw
        · rw [Finset.mem_biUnion] at hw
          obtain ⟨u', hu', h⟩ := hw
          exact ⟨u', Finset.mem_of_mem_erase hu', h⟩
        · exact ⟨u, huJ, (Finset.mem_filter.mp hw).1⟩
      have h5 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at h5
      have : (d - 1) * (m + 1) = (d - 1) * m + (d - 1) := by ring
      omega

end W298B

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00760.main := by
  intro V _ G _ d hd2 hG hd J hJ
  obtain ⟨r, hr⟩ := hJ
  exact W298B.step G d hG hd (by omega) r J.card J rfl ⟨r, hr⟩
