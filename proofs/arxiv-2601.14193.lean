import OMAStatements.S_arxiv_2601_14193
import Mathlib

open scoped ZeroAtInfty

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_14193.main := by
  intro X _ _ _ M h
  have h' : ∀ f : C₀(X, ℂ), ∃ C : ℝ, ∀ μ : M, ‖μ.1 f‖ ≤ C := fun f => by
    obtain ⟨C, hC⟩ := h f
    exact ⟨C, fun μ => hC μ.1 μ.2⟩
  obtain ⟨C, hC⟩ := banach_steinhaus h'
  exact ⟨C, fun μ hμ => hC ⟨μ, hμ⟩⟩
