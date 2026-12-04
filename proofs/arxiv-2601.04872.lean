import OMAStatements.S_arxiv_2601_04872

namespace OMA.P_arxiv_2601_04872

open OMA.S_arxiv_2601_04872

theorem solution : type_of% @OMA.S_arxiv_2601_04872.main := by
  intro Γ _ H J hsurj
  -- Bijection between J ⧸ (H ⊓ J).subgroupOf J and Γ ⧸ H via j · (H ∩ J) ↦ j · H!
  let K : Subgroup J := (H ⊓ J).subgroupOf J
  let f : J ⧸ K → Γ ⧸ H := Quotient.lift (fun j : J => QuotientGroup.mk (s := H) (j : Γ)) (by
    intro j₁ j₂ hrel
    change (QuotientGroup.leftRel K) j₁ j₂ at hrel
    rw [QuotientGroup.leftRel_apply] at hrel
    change QuotientGroup.mk (s := H) (j₁ : Γ) = QuotientGroup.mk (s := H) (j₂ : Γ)
    rw [QuotientGroup.eq]
    exact hrel.1)
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      obtain ⟨j₁, rfl⟩ := Quotient.exists_rep x
      obtain ⟨j₂, rfl⟩ := Quotient.exists_rep y
      change QuotientGroup.mk (s := H) (j₁ : Γ) = QuotientGroup.mk (s := H) (j₂ : Γ) at hxy
      rw [QuotientGroup.eq] at hxy
      change QuotientGroup.mk (s := K) j₁ = QuotientGroup.mk (s := K) j₂
      rw [QuotientGroup.eq]
      exact ⟨hxy, (j₁⁻¹ * j₂).2⟩
    · intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      -- Since H → Γ ⧸ J is surjective, ∃ h ∈ H with h⁻¹ * g ∈ J (Wait: we want g = j * h with j ∈ J, h ∈ H!)
      -- Take g⁻¹: ∃ h ∈ H with QuotientGroup.mk (s := J) h = QuotientGroup.mk (s := J) g⁻¹
      -- So h⁻¹ * g⁻¹ ∈ J, hence g * h ∈ J! Then (g * h)⁻¹ * g = h⁻¹ ∈ H!
      obtain ⟨⟨h, hh⟩, hq⟩ := hsurj (QuotientGroup.mk g⁻¹)
      have hmem : h⁻¹ * g⁻¹ ∈ J := by
        have : QuotientGroup.mk (s := J) h = QuotientGroup.mk (s := J) g⁻¹ := hq
        rwa [QuotientGroup.eq] at this
      have hgh : g * h ∈ J := by
        have := J.inv_mem hmem
        simpa [mul_inv_rev] using this
      refine ⟨QuotientGroup.mk (s := K) ⟨g * h, hgh⟩, ?_⟩
      change QuotientGroup.mk (s := H) (g * h) = QuotientGroup.mk (s := H) g
      rw [QuotientGroup.eq]
      have : (g * h)⁻¹ * g = h⁻¹ := by group
      rw [this]
      exact H.inv_mem hh
  rw [Subgroup.relIndex, Subgroup.index_eq_card, Subgroup.index_eq_card]
  exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm

end OMA.P_arxiv_2601_04872

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04872.main :=
  OMA.P_arxiv_2601_04872.solution
