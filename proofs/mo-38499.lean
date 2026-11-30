import OMAStatements.S_mo_38499

open CategoryTheory TopCat

theorem OMA.solution : type_of% @OMA.S_mo_38499.main := by
  intro X F G φ hφ x
  haveI : Mono φ := hφ
  exact (mono_iff_injective ((TopCat.Presheaf.stalkFunctor (Type _) x).map φ.1)).mp
    (TopCat.Presheaf.stalk_mono_of_mono φ x)
