import OMAStatements.S_arxiv_2601_04872

open Subgroup

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04872.main := by
  intro G _ H J hs
  have htop : H ⊔ J = ⊤ := eq_top_iff.mpr fun g _ => by
    obtain ⟨h,hh⟩ := hs (g : G ⧸ J)
    have hj : h.val⁻¹*g ∈ J := QuotientGroup.eq.mp hh
    have hh' : h.val ∈ H ⊔ J := (le_sup_left : H ≤ H ⊔ J) h.property
    have hj' : h.val⁻¹*g ∈ H ⊔ J := (le_sup_right : J ≤ H ⊔ J) hj
    simpa using (H⊔J).mul_mem hh' hj'
  rw [inf_relIndex_right, ← relIndex_sup_left J H, htop, relIndex_top_right]
