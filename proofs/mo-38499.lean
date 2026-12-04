import OMAStatements.S_mo_38499
open CategoryTheory TopCat in
theorem OMA.solution : type_of% @OMA.S_mo_38499.main := by
  intro X F G φ hφ x
  have h := TopCat.Presheaf.stalk_mono_of_mono φ x
  exact (CategoryTheory.mono_iff_injective _).mp h
