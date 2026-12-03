import OMAStatements.S_mo_77949

open OMA.S_mo_77949

theorem OMA.solution : type_of% @OMA.S_mo_77949.main := by
  intro V _ k F
  classical
  have closed : ∀ ⦃v w : V⦄, v ∈ terminal F → Arc F v w → w ∈ terminal F := by
    intro v w hv h
    change ∀ ⦃u : V⦄, Reaches F w u → Reaches F u w
    have evw : Reaches F v w := Relation.ReflTransGen.single h
    intro u hwu
    exact (hv (evw.trans hwu)).trans evw
  have reachable : ∀ v : V, ∃ w ∈ terminal F, Reaches F v w := by
    let desc (v : V) : Finset V := Finset.univ.filter (Reaches F v)
    have mem_desc (v w : V) : w ∈ desc v ↔ Reaches F v w := by simp [desc]
    intro v
    have hv : v ∈ desc v := (mem_desc v v).2 Relation.ReflTransGen.refl
    obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image (desc v)
      (fun u => (desc u).card) ⟨v, hv⟩
    refine ⟨w, ?_, (mem_desc v w).1 hw⟩
    change ∀ ⦃u : V⦄, Reaches F w u → Reaches F u w
    intro u hwu
    have hu : u ∈ desc v := (mem_desc v u).2 (((mem_desc v w).1 hw).trans hwu)
    have hsub : desc u ⊆ desc w := fun x hx =>
      (mem_desc w x).2 (hwu.trans ((mem_desc u x).1 hx))
    have heq := Finset.eq_of_subset_of_card_le hsub (hmin u hu)
    exact (mem_desc u w).1 (heq ▸ (mem_desc w w).2 Relation.ReflTransGen.refl)
  refine ⟨⟨closed, reachable⟩, ?_⟩
  intro S hS v hv
  have lift {x y : V} (hxy : Reaches F x y) (hx : x ∈ S) : y ∈ S := by
    induction hxy with
    | refl => exact hx
    | tail _ edge ih => exact hS.1 ih edge
  obtain ⟨w, hw, hvw⟩ := hS.2 v
  exact lift (hv hvw) hw
