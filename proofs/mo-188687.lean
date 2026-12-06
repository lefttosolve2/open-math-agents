import OMAStatements.S_mo_188687

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_188687.main := by
  intro A B C D _ _ _ _ Gₗ G Fₗ F K H adjG adjF _ _ _ _ θ b
  haveI : IsIso adjG.unit := adjG.unit_isIso_of_L_fully_faithful
  haveI : IsIso adjF.counit := adjF.counit_isIso_of_R_fully_faithful
  infer_instance
