import OMAStatements.S_mo_472149

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_472149.main := by
  intro n M hM π v c hc
  have hn := hc.three_le_length
  have h₁ := c.adj_getVert_succ (show 0 < c.length by omega)
  have h₂ := c.adj_getVert_succ (show 1 < c.length by omega)
  have hleft : M.Adj (π.symm (c.getVert 1)) (π.symm (c.getVert 0)) := by
    obtain ⟨a,b,hab,ha,hb⟩ := (map_adj _ _ _ _).mp h₁.symm
    simpa only [← ha, ← hb, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] using hab
  have hright : M.Adj (π.symm (c.getVert 1)) (π.symm (c.getVert 2)) := by
    obtain ⟨a,b,hab,ha,hb⟩ := (map_adj _ _ _ _).mp h₂
    simpa only [← ha, ← hb, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] using hab
  obtain ⟨w,_,hw⟩ := hM (π.symm (c.getVert 1))
  apply hc.getVert_sub_one_ne_getVert_add_one (show 1 ≤ c.length by omega)
  exact π.symm.injective ((hw _ hleft).trans (hw _ hright).symm)
