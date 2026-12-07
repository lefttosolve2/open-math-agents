import FormalConjectures.WrittenOnTheWallII.GraphConjecture3
import Mathlib.Combinatorics.SimpleGraph.Star

open SimpleGraph Finset

theorem OMA.solution : type_of% @WrittenOnTheWallII.GraphConjecture3.conjecture3 := by
  intro V _ _ G _ _ hc
  classical
  obtain ⟨v, -, hv⟩ := mem_image.mp (show MaxTemp G ∈ univ.image (temp_v G) from max'_mem _ _)
  have h1 : (G.degree v : ℝ) ≤ Ls G := by
    obtain ⟨T, hHT, hTG, ht⟩ := hc.exists_isTree_le_of_le_of_isAcyclic inf_le_left
      ((isTree_starGraph v).isAcyclic.anti inf_le_right)
    have hdeg : G.degree v ≤ T.degree v := card_le_card
      (Set.toFinset_subset_toFinset.2 fun w (h : G.Adj v w) => hHT ⟨h, starGraph_center_adj h.ne⟩)
    have hsum := sum_le_sum (s := univ) fun u _ => show 2 + (if u = v then T.degree u else 0) ≤
        T.degree u + (if T.degree u = 1 then 1 else 0) + (if u = v then 2 else 0) by
      have := ht.connected.preconnected.degree_pos_of_nontrivial u
      split_ifs <;> omega
    simp [sum_add_distrib] at hsum
    have := T.sum_degrees_eq_twice_card_edges; have := ht.card_edgeFinset
    let S := G.toSubgraph T hTG
    exact le_csSup_of_le (Set.toFinite _).bddAbove
      ⟨S, ⟨Set.mem_univ, (S.spanningCoeEquivCoeOfSpanning Set.mem_univ).isTree_iff.1 ht⟩, rfl⟩
      (by simpa [S] using (show G.degree v ≤ #(univ.filter fun x => T.degree x = 1) by omega))
  have hn := G.degree_lt_card_verts v
  have h2 : (G.indepDominationNumber : ℝ) + G.degree v ≤ Fintype.card V := by
    let A := univ.filter fun s : Finset V => G.IsIndepSet s
    obtain ⟨s, hvs, hmax⟩ := A.exists_le_maximal (a := {v}) (by simp [A, SimpleGraph.IsIndepSet])
    have hs : G.IsIndepSet s := (mem_filter.mp hmax.prop).2
    have hdom : G.IsDominating s := fun x => by
      by_contra! h
      exact h.1 (hmax.2 (by simp [A]; exact hs.insert fun a ha _ => ⟨h.2 a ha, fun h' => h.2 a ha h'.symm⟩)
        (subset_insert ..) (mem_insert_self ..))
    have hsmall : G.indepDominationNumber ≤ #s := Nat.sInf_le ⟨s, hs, hdom, rfl⟩
    have := card_le_card (s := s) (t := (G.neighborFinset v)ᶜ) fun w hw => by
      simp; exact fun h => hs (hvs (by simp)) hw h.ne h
    rw [card_compl, card_neighborFinset_eq_degree] at this
    norm_cast; omega
  apply h1.trans'
  rw [← hv, temp_v, if_neg hn.ne', ← mul_div_assoc, div_le_iff₀ (by simpa using hn)]
  nlinarith [Nat.cast_nonneg (α := ℝ) (G.degree v)]
