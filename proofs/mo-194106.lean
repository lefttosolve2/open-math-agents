import OMAStatements.S_mo_194106
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_194106.main := by
  refine ⟨⟨AddCommGrpCat.adj⟩, Abelian.DoldKan.equivalence, ?_⟩
  exact ⟨(Adjunction.whiskerRight SimplexCategoryᵒᵖ AddCommGrpCat.adj).comp
    Abelian.DoldKan.equivalence.toAdjunction⟩
