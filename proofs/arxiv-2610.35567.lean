import OMAStatements.S_arxiv_2610_35567

open OMA.S_arxiv_2610_35567 Submodule LinearMap

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35567.main := by
  intro V _ _ _ B hB U₁ U₂ U₃ h₁₂ h₂₃ h₁ h₂
  have c₁ := B.isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl h₁
  have c₂ := B.isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl h₂
  let W₁ := difference B U₂ U₁
  let W₂ := difference B U₃ U₂
  let W := difference B U₃ U₁
  have h₁U : W₁ ≤ U₂ := inf_le_left
  have h₂O : W₂ ≤ B.orthogonal U₂ := inf_le_right
  have h₂W : W₂ ≤ W := inf_le_inf_left _ (B.orthogonal_le h₁₂)
  have h₁W : W₁ ≤ W := inf_le_inf_right _ h₂₃
  have hUs : U₁ ⊔ W₁ = U₂ := by
    change U₁ ⊔ (U₂ ⊓ B.orthogonal U₁) = U₂
    rw [inf_comm U₂, ← sup_inf_assoc_of_le _ h₁₂, c₁.sup_eq_top, top_inf_eq]
  change Disjoint W₁ W₂ ∧ W₁ ⊔ W₂ = W ∧ difference B W W₁ = W₂
  refine ⟨c₂.disjoint.mono h₁U h₂O, le_antisymm (sup_le h₁W h₂W) ?_, ?_⟩
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ U₂ ⊔ B.orthogonal U₂ by rw [c₂.sup_eq_top]; trivial)
    have hbW : b ∈ W₂ := by
      refine ⟨?_, hb⟩
      change b ∈ U₃
      have he := U₃.sub_mem hx.1 (h₂₃ ha)
      rwa [add_sub_cancel_left] at he
    have haW : a ∈ W₁ := by
      refine ⟨ha, ?_⟩
      change a ∈ B.orthogonal U₁
      have he := (B.orthogonal U₁).sub_mem hx.2 (h₂W hbW).2
      rwa [add_sub_cancel_right] at he
    exact Submodule.mem_sup.mpr ⟨a,haW,b,hbW,rfl⟩
  · apply le_antisymm
    · rintro x ⟨hxW,hxO⟩
      refine ⟨hxW.1, (B.mem_orthogonal_iff).mpr ?_⟩
      intro y hy
      have hy' : y ∈ U₁ ⊔ W₁ := hUs.symm ▸ hy
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy'
      rw [map_add, LinearMap.add_apply,
        B.mem_orthogonal_iff.mp hxW.2 a ha, B.mem_orthogonal_iff.mp hxO b hb, add_zero]
    · exact le_inf h₂W (h₂O.trans (B.orthogonal_le h₁U))
