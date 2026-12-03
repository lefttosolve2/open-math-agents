import OMAStatements.S_arxiv_2601_04872

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04872.main := by
  intro Γ _ H J hsurj
  have htop : J ⊔ H = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨⟨h, hh⟩, hg⟩ := hsurj (g : Γ ⧸ J)
    have hmem : h⁻¹ * g ∈ J := QuotientGroup.eq.1 hg
    rw [Subgroup.mem_sup]
    exact ⟨h⁻¹ * g, hmem, h, hh, by rw [mul_comm (h⁻¹ * g) h, ← mul_assoc, mul_inv_cancel, one_mul]⟩
  have := Subgroup.relIndex_sup_right (H := J) (K := H)
  rw [htop, Subgroup.relIndex_top_right] at this
  rw [this, Subgroup.inf_relIndex_right]
