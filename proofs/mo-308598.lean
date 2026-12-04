import OMAStatements.S_mo_308598
theorem OMA.solution : type_of% @OMA.S_mo_308598.main := by
  intro R M _ _ _ hfin hnt
  haveI : IsCoatomic (Submodule R M) :=
    CompleteLattice.coatomic_of_top_compact
      ((Submodule.fg_iff_compact ⊤).mp (Module.finite_def.mp hfin))
  rcases eq_top_or_exists_le_coatom (⊥ : Submodule R M) with h | ⟨N, hN, _⟩
  · exact absurd h bot_ne_top
  · exact ⟨N, hN⟩
