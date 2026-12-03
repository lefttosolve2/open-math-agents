import OMAStatements.S_arxiv_2601_04872
import Mathlib

/-!
Surjectivity of H onto the quotient by J says that H and J generate the whole group. By the
second isomorphism theorem the index of H in the join of H and J equals the relative index of H
in J, which is the relative index of the intersection in J.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04872.main := by
  intro Γ _ H J hsurj
  have htop : H ⊔ J = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨h, hh⟩ := hsurj (g : Γ ⧸ J)
    have h1 : (h : Γ)⁻¹ * g ∈ J := QuotientGroup.eq.mp hh
    have h2 : (h : Γ) * ((h : Γ)⁻¹ * g) ∈ H ⊔ J := Subgroup.mul_mem_sup h.2 h1
    rwa [mul_inv_cancel_left] at h2
  rw [Subgroup.inf_relIndex_right, ← Subgroup.relIndex_sup_left (K := H) (H := J), htop,
    Subgroup.relIndex_top_right]
