import OMAStatements.S_mo_394998

-- Credit: @Oceanswave

/-!
# Proof of MathOverflow 394998

As a direct consequence of the Yoneda lemma, the Yoneda embedding `yoneda : C ⥤ Cᵒᵖ ⥤ Type`
is both full and faithful. Mathlib registers both `CategoryTheory.Yoneda.yoneda_full` and
`CategoryTheory.Yoneda.yoneda_faithful` via `CategoryTheory.Yoneda.fullyFaithful`.
-/

/-- The Yoneda embedding of a small category is full and faithful. -/
theorem OMA.solution : type_of% @OMA.S_mo_394998.main := by
  intro _ _
  exact ⟨CategoryTheory.Yoneda.yoneda_full, CategoryTheory.Yoneda.yoneda_faithful⟩
