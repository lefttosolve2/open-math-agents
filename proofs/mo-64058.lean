import OMAStatements.S_mo_64058

-- Proof against a statement another account has sent (pull request 161832); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64058.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_64058.main := by
  intro K V I _ _ _ _ B S k h
  have hex : ∀ i, ∃ u, S i ⊆ u ∧ u ⊆ B i ∧ u.card = k i := fun i =>
    Finset.exists_subsuperset_card_eq (h i).1 (h i).2.1 (h i).2.2
  choose T hT using hex
  refine ⟨T, fun i => hT i, ?_⟩
  apply Submodule.span_mono
  apply Set.iUnion_mono
  intro i
  exact_mod_cast (hT i).1
