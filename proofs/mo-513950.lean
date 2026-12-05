import OMAStatements.S_mo_513950

namespace OMA.P_mo_513950

open OMA.S_mo_513950
open scoped TensorProduct

theorem solution : type_of% @OMA.S_mo_513950.main := by
  intro R S A B _ _ _ _ _ _ _ _ _ _ _ _ θ
  funext x
  simp only [Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]
  rfl

end OMA.P_mo_513950

theorem OMA.solution : type_of% @OMA.S_mo_513950.main :=
  OMA.P_mo_513950.solution
