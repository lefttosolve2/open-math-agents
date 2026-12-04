import OMAStatements.S_mo_157840

open SimpleGraph OMA.S_mo_157840 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157840.main) := by
  classical
  intro H
  obtain ⟨N,hN⟩ := H 2
  let V := Vertex N (fun _ => 0)
  obtain ⟨l,h⟩ := hN V (⊤ : SimpleGraph V) ⟨fun _ => 0,IsContained.of_le le_top⟩
  let leaf (e : TreeEdge 2) : Vertex 2 l := .inl ⟨e.val+1,by have := e.isLt; change e.val<6 at this; omega⟩
  let near (e : TreeEdge 2) : Vertex 2 l := if he : l e=0 then
    .inl ⟨e.val/2,by have := e.isLt; change e.val<6 at this; omega⟩ else
    .inr ⟨e,⟨l e-1,by omega⟩⟩
  have adj (e : TreeEdge 2) : (subdivision 2 l).Adj (near e) (leaf e) := by
    rw [subdivision,fromRel_adj]
    dsimp only [near,leaf]
    split_ifs with he
    · refine ⟨?_,Or.inl ⟨e,he,rfl,rfl⟩⟩
      intro hh
      have := congrArg Fin.val (Sum.inl.inj hh)
      dsimp at this
      omega
    · exact ⟨Sum.inr_ne_inl,Or.inl ⟨rfl,by dsimp; omega⟩⟩
  let edge (e : TreeEdge 2) : (subdivision 2 l).edgeSet := ⟨s(near e,leaf e),adj e⟩
  let e : TreeEdge 2 := ⟨2,by decide⟩
  let f : TreeEdge 2 := ⟨4,by decide⟩
  have disj (v : Vertex 2 l) : ¬ (v ∈ (edge e).val ∧ v ∈ (edge f).val) := by
    let label : Vertex 2 l → ℕ := Sum.elim (fun i => i.val) (fun z => z.1.val/2)
    have hn (t : TreeEdge 2) : label (near t) = t.val/2 := by dsimp [near]; split_ifs <;> rfl
    have hl (t : TreeEdge 2) : label (leaf t) = t.val+1 := rfl
    simp only [edge,Sym2.mem_iff]
    rintro ⟨ha,hb⟩
    rcases ha with ha|ha <;> rcases hb with hb|hb <;>
      have hh := congrArg label (ha.symm.trans hb) <;>
      simp only [hn,hl] at hh <;> exact absurd hh (by decide)
  have ne : edge e ≠ edge f := by
    intro eq'
    have m : near e ∈ (edge e).val := Sym2.mem_mk_left _ _
    exact disj _ ⟨m,eq' ▸ m⟩
  rcases h with h | h
  all_goals obtain ⟨j⟩ := h
  · have hn : leaf e ≠ leaf f := by intro h; exact (by decide : (3:ℕ) ≠ 5) (congrArg Fin.val (Sum.inl.inj h))
    have aa := j.map_rel_iff.mp (show (⊤ : SimpleGraph V).Adj (j (leaf e)) (j (leaf f)) from j.injective.ne hn)
    have hh := (fromRel_adj _ _ _).mp aa
    rcases hh.2 with ⟨k,_,h1,h2⟩ | ⟨k,_,h1,h2⟩ <;> 
      change _ = k.val/2 at h1 <;> change _ = k.val+1 at h2 <;>
      first | change 3 = k.val/2 at h1; change 5=k.val+1 at h2; omega | change 5 = k.val/2 at h1; change 3=k.val+1 at h2; omega
  · have aa := j.map_rel_iff.mp (show (⊤ : SimpleGraph V).Adj (j (edge e)) (j (edge f)) from j.injective.ne ne)
    obtain ⟨v,hv,hw⟩ := (lineGraph_adj_iff_exists.mp aa).2
    exact disj v ⟨hv,hw⟩
