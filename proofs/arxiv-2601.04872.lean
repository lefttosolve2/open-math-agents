import OMAStatements.S_arxiv_2601_04872

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04872.main := by
  intro Γ _ H J hsurj
  let f : J →* Γ ⧸ H := (QuotientGroup.mk' H).comp J.subtype
  have hf_surj : Function.Surjective f := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨h, hh⟩ := hsurj (QuotientGroup.mk x)
      have hmem : h.val⁻¹ * x ∈ J := by
        have := QuotientGroup.eq.mp hh
        exact this
      refine ⟨⟨h.val⁻¹ * x, hmem⟩, ?_⟩
      change (QuotientGroup.mk (h.val⁻¹ * x) : Γ ⧸ H) = QuotientGroup.mk x
      rw [QuotientGroup.eq]
      have : (h.val⁻¹ * x)⁻¹ * x = h.val := by
        rw [mul_inv_rev, inv_inv, mul_comm x⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      rw [this]
      exact h.property
  have hf_ker : f.ker = (H ⊓ J).subgroupOf J := by
    ext j
    simp only [f, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
      Subgroup.mem_inf]
    exact ⟨fun hj => ⟨hj, j.property⟩, fun hj => hj.1⟩
  have e : (J ⧸ (H ⊓ J).subgroupOf J) ≃* (Γ ⧸ H) :=
    (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
  unfold Subgroup.relIndex Subgroup.index
  exact (Nat.card_congr e.toEquiv).symm
