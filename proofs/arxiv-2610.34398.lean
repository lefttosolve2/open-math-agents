import OMAStatements.S_arxiv_2610_34398
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_34398.main := by

  intro k R _ _ _ _ T T₀ _ g hg
  obtain ⟨hT₀, hfac⟩ := hg
  refine ⟨⟨T₀, hT₀, CategoryTheory.CategoryStruct.id T₀, inferInstance⟩, ?_⟩
  intro X hX h
  obtain ⟨Y, hY, p, hp⟩ := hX
  haveI := hp
  haveI : CategoryTheory.Projective (ModuleCat.of R R) :=
    (IsProjective.iff_projective R).mp inferInstance
  obtain ⟨v, hv⟩ := hfac Y hY (CategoryTheory.Projective.factorThru h p)
  exact ⟨CategoryTheory.CategoryStruct.comp v p, by
    rw [← CategoryTheory.Category.assoc, hv, CategoryTheory.Projective.factorThru_comp]⟩
