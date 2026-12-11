import OMAStatements.S_wpc_homological_mirror_symmetry

open OMA.S_wpc_homological_mirror_symmetry

theorem OMA.solution : type_of% @OMA.S_wpc_homological_mirror_symmetry.main := by
  intro n X
  refine ⟨X, ⟨⟨⟨CategoryTheory.Discrete PUnit⟩, ⟨CategoryTheory.Discrete PUnit⟩, ?_⟩⟩⟩
  exact ⟨CategoryTheory.Equivalence.refl⟩
