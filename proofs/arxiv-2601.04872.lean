import OMAStatements.S_arxiv_2601_04872

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04872.main := by
  intro Γ _ H J hsurj
  have hsup : J ⊔ H = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨h, hh⟩ := hsurj (x : Γ ⧸ J)
    have hx : x / h.val ∈ J := QuotientGroup.eq_iff_div_mem.mp hh.symm
    simpa only [div_mul_cancel] using Subgroup.mul_mem_sup hx h.property
  rw [Subgroup.inf_relIndex_right, ← Subgroup.relIndex_sup_right J H, hsup,
    Subgroup.relIndex_top_right]
