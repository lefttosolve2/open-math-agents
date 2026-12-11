import FormalConjectures.Wikipedia.VizingConjecture

open SimpleGraph Finset

theorem OMA.solution : type_of% @VizingConjecture.vizing_conjecture.variants.clark_suen := by
  intro α β _ _ _ _ G H
  classical
  obtain ⟨D, hD, hDc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  obtain ⟨U, hU, hUc⟩ := exists_isNDominatingSet_dominationNumber G
  have hc (x) : ∃ u ∈ U, x = u ∨ G.Adj x u := by have := hU x; grind
  choose c hcU hcA using hc
  let P (u : α) := (D.filter (c ·.1 = u)).image Prod.snd
  let Q (u : α) (y : β) := y ∉ P u ∧ ∀ z ∈ P u, ¬H.Adj y z
  have s2 : ∑ u ∈ U, (P u).card ≤ D.card :=
    (sum_le_sum fun _ _ => card_image_le).trans (card_eq_sum_card_fiberwise fun p _ => hcU p.1).ge
  have s3 (y : β) : (U.filter (Q · y)).card ≤ (D.filter (·.2 = y)).card := by
    have := card_sdiff_add_card_eq_card (filter_subset (Q · y) U)
    have := (dominationNumber_le_of_isDominating G ((D.filter (·.2 = y)).image Prod.fst ∪ U \ U.filter (Q · y)) fun x => by
      by_cases hx : c x ∈ U.filter (Q · y)
      · obtain ⟨-, hyP, hyA⟩ := mem_filter.1 hx
        rcases hD (x, y) with h | ⟨⟨w, z⟩, hw, hadj⟩
        · exact (hyP (mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_coe.1 h, rfl⟩, rfl⟩)).elim
        · rcases boxProd_adj.1 hadj with ⟨hxw, hyz⟩ | ⟨hyz, hxw⟩
          · exact .inr ⟨w, mem_coe.2 (mem_union_left _ (mem_image.2
              ⟨(w, z), mem_filter.2 ⟨mem_coe.1 hw, hyz.symm⟩, rfl⟩)), hxw⟩
          · exact (hyA z (mem_image.2 ⟨(w, z), mem_filter.2 ⟨mem_coe.1 hw, congrArg c hxw.symm⟩, rfl⟩) hyz).elim
      · rcases hcA x with h | h
        · exact .inl (by rw [h]; exact mem_coe.2 (mem_union_right _ (mem_sdiff.2 ⟨hcU x, hx⟩)))
        · exact .inr ⟨c x, mem_coe.2 (mem_union_right _ (mem_sdiff.2 ⟨hcU x, hx⟩)), h⟩).trans
      ((card_union_le _ _).trans (add_le_add card_image_le le_rfl))
    omega
  have s4 : ∑ u ∈ U, (univ.filter (Q u)).card ≤ D.card :=
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow Q).trans_le
      ((sum_le_sum fun y _ => s3 y).trans (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).ge)
  have := sum_le_sum (s := U) fun u _ =>
    (dominationNumber_le_of_isDominating H (P u ∪ univ.filter (Q u)) fun y => by grind).trans (card_union_le _ _)
  simp [sum_add_distrib, hUc] at this
  omega
