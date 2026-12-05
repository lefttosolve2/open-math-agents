import OMAStatements.S_mo_194106

-- Problem: Homological algebra is linearized homotopical algebra?
-- Upstream: formal-conjectures statements/mo-194106.lean:0 (declaration OMA.S_mo_194106.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open CategoryTheory

/-- The free/forget adjunction for abelian groups is `AddCommGrpCat.adj`; whiskering it
degreewise gives an adjunction between simplicial sets and simplicial abelian groups, and
composing with the Dold–Kan equivalence (as an adjunction) gives the required one. -/
theorem OMA.solution : type_of% @OMA.S_mo_194106.main := by
  refine ⟨⟨AddCommGrpCat.adj⟩, CategoryTheory.Abelian.DoldKan.equivalence, ⟨?_⟩⟩
  exact (AddCommGrpCat.adj.whiskerRight SimplexCategoryᵒᵖ).comp
    CategoryTheory.Abelian.DoldKan.equivalence.toAdjunction
