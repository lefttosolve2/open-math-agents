import OMAStatements.S_mo_316655

open AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_316655.main := by
  intro X Y f hf
  rw [← IsImmersion.isImmersion_iff_exists, isImmersion_iff]
  exact and_iff_right hf
