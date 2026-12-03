import OMAStatements.S_mo_513950

open KaehlerDifferential

theorem OMA.solution : type_of% @OMA.S_mo_513950.main := by
  intro R S A B _ _ _ _ _ _ _ _ _ _ _ _ θ
  funext x
  simp [Function.comp_def, tensorKaehlerEquiv_tmul_D, linearMapEquivDerivation]
  rfl
