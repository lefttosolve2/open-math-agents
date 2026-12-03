import OMAStatements.S_arxiv_2601_04872
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04872.main := by
  intro Γ _ H J hs
  have htop : J ⊔ H = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨h, hh⟩ := hs (g : Γ ⧸ J)
    have : (h.val)⁻¹ * g ∈ J := QuotientGroup.eq.mp hh
    have : g = h.val * ((h.val)⁻¹ * g) := by group
    rw [this, sup_comm]
    exact Subgroup.mul_mem_sup h.2 ‹_›
  rw [Subgroup.inf_relIndex_right, ← Subgroup.relIndex_sup_right J H, htop, Subgroup.relIndex_top_right]
