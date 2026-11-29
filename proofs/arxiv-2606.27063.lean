import OMAStatements.S_arxiv_2606_27063
import Mathlib

-- Example 4.1 of arXiv:2606.27063, semibrick part. Evaluating the commutation squares at the
-- arrows with index l gives f₂ = f₁ and f₃ = f₂ for an endomorphism of X_l, and every linear
-- endomorphism of k is a scalar. For l ≠ m the squares at index l give f₂ = 0 and f₃ = 0, and
-- the square of α at index m gives f₁ = 0.

namespace OMA.Proof_arxiv_2606_27063

open OMA.S_arxiv_2606_27063

theorem main_proof : type_of% @OMA.S_arxiv_2606_27063.main := by
  intro k _ r _
  refine ⟨?_, ?_⟩
  · intro l f₁ f₂ f₃ h
    obtain ⟨hα, hβ⟩ := h
    have h1 := hα l
    have h2 := hβ l
    simp only [X, if_true, LinearMap.comp_id, LinearMap.id_comp] at h1 h2
    subst h1
    subst h2
    refine ⟨f₃ 1, ?_, ?_, ?_⟩ <;>
    · apply LinearMap.ext_ring
      simp
  · intro l m hlm f₁ f₂ f₃ h
    obtain ⟨hα, hβ⟩ := h
    have h1 := hα l
    have h2 := hβ l
    have h3 := hα m
    have hml : m ≠ l := fun h => hlm h.symm
    simp only [X, if_true, if_neg hlm, if_neg hml, LinearMap.comp_id, LinearMap.id_comp,
      LinearMap.zero_comp, LinearMap.comp_zero] at h1 h2 h3
    exact ⟨h3.symm, h1, h2⟩

end OMA.Proof_arxiv_2606_27063

open OMA.Proof_arxiv_2606_27063 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_27063.main := main_proof
