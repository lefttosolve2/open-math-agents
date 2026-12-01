import FormalConjectures.WrittenOnTheWallII.GraphConjecture3
import Mathlib.Combinatorics.SimpleGraph.Star

open SimpleGraph Finset in
theorem OMA.solution : type_of% @WrittenOnTheWallII.GraphConjecture3.conjecture3 := by
  intro V _ _ G _ _ hc
  classical
  obtain ⟨v, -, hv⟩ := mem_image.1 (max'_mem (univ.image (temp_v G)) (image_nonempty.2 univ_nonempty))
  have h1 : (G.degree v : ℝ) ≤ Ls G := by
    obtain ⟨T, hHT, hTG, ht⟩ := hc.exists_isTree_le_of_le_of_isAcyclic
      (H := G ⊓ starGraph v) inf_le_left ((isTree_starGraph v).isAcyclic.anti inf_le_right)
    have hdeg : G.degree v ≤ T.degree v := card_le_card fun w hw => by
      have h := (G.mem_neighborFinset v w).1 hw
      exact (T.mem_neighborFinset v w).2 (hHT ⟨h, starGraph_center_adj h.ne⟩)
    have hsum := sum_le_sum (s := univ) fun u _ =>
      show 2 + (if u = v then T.degree v else 0) ≤
          T.degree u + (if T.degree u = 1 then 1 else 0) + (if u = v then 2 else 0) by
        have := ht.connected.preconnected.degree_pos_of_nontrivial u
        split_ifs <;> (try subst u) <;> omega
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ,
      if_true, sum_boole] at hsum
    have := T.sum_degrees_eq_twice_card_edges; have := ht.card_edgeFinset
    simp at hsum
    let S := G.toSubgraph T hTG
    have iso : S.coe ≃g T := { toEquiv := Equiv.Set.univ V, map_rel_iff' := by intros; rfl }
    have hcard : G.degree v ≤ (S.verts.toFinset.filter fun x => S.degree x = 1).card := by
      simpa [S, degree_toSubgraph] using show G.degree v ≤ (univ.filter fun x => T.degree x = 1).card by omega
    exact (Nat.cast_le.2 hcard).trans <| le_csSup
      ⟨Fintype.card V, by rintro _ ⟨_, _, rfl⟩; exact Nat.cast_le.2 (card_le_univ _)⟩
      ⟨S, ⟨toSubgraph.isSpanning T hTG, iso.isTree_iff.2 ht⟩, rfl⟩
  have h2 : (G.indepDominationNumber : ℝ) + G.degree v ≤ Fintype.card V := by
    obtain ⟨s, hvs, hmax⟩ := (univ.filter fun s : Finset V => G.IsIndepSet s).exists_le_maximal
      (a := {v}) (by simp [SimpleGraph.IsIndepSet])
    have hs : G.IsIndepSet s := (mem_filter.1 hmax.prop).2
    have hdom : G.IsDominating s := fun x => by
      by_contra! h
      exact h.1 <| hmax.2 (mem_filter.2 ⟨mem_univ _, by
        rw [coe_insert]; exact hs.insert fun a ha _ => ⟨h.2 a ha, fun h' => h.2 a ha h'.symm⟩⟩)
        (subset_insert _ _) (mem_insert_self ..)
    have : G.indepDominationNumber ≤ s.card := Nat.sInf_le ⟨s, hs, hdom, rfl⟩
    have hd : Disjoint s (G.neighborFinset v) := disjoint_left.2 fun w hw hw' => by
      have h := (G.mem_neighborFinset v w).1 hw'; exact hs (hvs (by simp)) hw h.ne h
    have hcu := (s ∪ G.neighborFinset v).card_le_univ
    rw [card_union_of_disjoint hd, card_neighborFinset_eq_degree] at hcu
    exact mod_cast (show G.indepDominationNumber + G.degree v ≤ Fintype.card V by omega)
  have hn := G.degree_lt_card_verts v
  unfold MaxTemp; rw [← hv]
  refine le_trans ?_ h1
  rw [temp_v, if_neg hn.ne', ← mul_div_assoc, div_le_iff₀ (sub_pos.2 (mod_cast hn))]
  nlinarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (G.degree v))]
