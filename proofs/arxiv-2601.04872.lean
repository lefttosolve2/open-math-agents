import OMAStatements.S_arxiv_2601_04872

/-!
Proof of `OMA.S_arxiv_2601_04872.main`: surjectivity of `H → Γ ⧸ J` gives `H ⊔ J = ⊤`,
and the second isomorphism theorem for relative indices yields `H.index = (H ⊓ J).relIndex J`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04872.main := by
  intro Γ _ H J hsurj
  have hsup : H ⊔ J = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨h, hh⟩ := hsurj (g : Γ ⧸ J)
    have hj : h.1⁻¹ * g ∈ J := QuotientGroup.eq.mp hh
    have hg : g = h.1 * (h.1⁻¹ * g) := by simp
    rw [hg]
    exact Subgroup.mul_mem_sup h.2 hj
  have hrel : (H ⊓ J).relIndex J = H.relIndex J := by
    simp only [Subgroup.relIndex]
    congr 1
    ext j
    simp
  rw [hrel, ← Subgroup.relIndex_sup_left, hsup, Subgroup.relIndex_top_right]
