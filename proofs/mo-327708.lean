import OMAStatements.S_mo_327708

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_327708.main := by
  intro k A M V _ _ _ _ _ _ _ _ _ _ diagram
  classical
  have hfree : (hasse V).CliqueFree 3 := cliqueFree_hasse_three
  refine ⟨?_, ?_, ?_⟩
  · let G := hasse V
    change G.edgeSet.ncard ≤ _
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    have hbound := hfree.card_edgeFinset_le (r := 2)
    have hz : (Fintype.card V % 2).choose 2 = 0 :=
      Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by decide))
    simp only [Nat.reduceSub, mul_one, Nat.reduceMul, hz, add_zero] at hbound
    exact hbound.trans (Nat.div_le_div_right (Nat.sub_le _ _))
  · intro hss
    letI := hss
    have hnocmp {x y : V} (hxy : x < y) : False := by
      let X : LowerSet V := ⟨Set.Iic x, fun _ _ h h' => h.trans h'⟩
      obtain ⟨Z,hZ⟩ := exists_isCompl (diagram X)
      let Y := diagram.symm Z
      have hXY : IsCompl X Y := by simpa only [Y, diagram.symm_apply_apply] using diagram.symm.isCompl hZ
      have hy : y ∈ X ⊔ Y := by rw [hXY.sup_eq_top]; trivial
      have hy' : y ∈ Y := hy.resolve_left hxy.not_ge
      have hx : x ∈ X ⊓ Y := ⟨le_rfl, Y.lower hxy.le hy'⟩
      rw [hXY.inf_eq_bot] at hx
      exact hx
    ext x y
    exact ⟨fun h => h.elim (fun h => hnocmp h.lt) (fun h => hnocmp h.lt), False.elim⟩
  · intro ht
    by_contra! h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 3) ≤ Fintype.card V by simpa using Nat.succ_le_of_lt h)
    rw [ht] at hfree
    exact (Embedding.completeGraph e).isContained.not_cliqueFree hfree
