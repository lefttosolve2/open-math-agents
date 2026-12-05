import OMAStatements.S_arxiv_2601_14193
import Mathlib

/-!
This is the uniform boundedness principle (Banach-Steinhaus) on the Banach space `C₀(X, ℂ)`:
a family of continuous linear functionals that is pointwise bounded is bounded in norm.
The family is indexed by the subtype of `M`.
-/

open scoped ZeroAtInfty in
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_14193.main := by
  intro X _ _ _ M h
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun μ : M => (μ : C₀(X, ℂ) →L[ℂ] ℂ)) (fun f => by
    obtain ⟨C, hC⟩ := h f
    exact ⟨C, fun μ => hC μ μ.2⟩)
  exact ⟨C, fun μ hμ => hC ⟨μ, hμ⟩⟩
