import OMAStatements.S_arxiv_2601_04872
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04872.main := by
  intro Γ _ H J hs
  have htop : J ⊔ H = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨h, hh⟩ := hs (g : Γ ⧸ J)
    have hmem : (h : Γ)⁻¹ * g ∈ J := by
      rw [← QuotientGroup.eq]; exact hh
    have : g = ((h : Γ)⁻¹ * g) * (h : Γ) := by rw [mul_comm, mul_inv_cancel_left]
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hmem) (Subgroup.mem_sup_right h.2)
  rw [Subgroup.inf_relIndex_right, ← Subgroup.relIndex_sup_right, htop, Subgroup.relIndex_top_right]
