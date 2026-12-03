import OMAStatements.S_arxiv_2601_14193

namespace OMA.P_arxiv_2601_14193

open OMA.S_arxiv_2601_14193
open scoped ZeroAtInfty

theorem solution : ∀ {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (M : Set (C₀(X, ℂ) →L[ℂ] ℂ))
    (h : ∀ f : C₀(X, ℂ), ∃ C : ℝ, ∀ μ ∈ M, ‖μ f‖ ≤ C),
    ∃ C : ℝ, ∀ μ ∈ M, ‖μ‖ ≤ C := by
  intro X _ _ _ M h
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun μ : M => (μ : C₀(X, ℂ) →L[ℂ] ℂ))
    (fun f => by
      obtain ⟨C, hCf⟩ := h f
      exact ⟨C, fun μ => hCf μ.1 μ.2⟩)
  exact ⟨C, fun μ hμ => hC ⟨μ, hμ⟩⟩

end OMA.P_arxiv_2601_14193

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_14193.main := OMA.P_arxiv_2601_14193.solution
