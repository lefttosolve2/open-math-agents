import OMAStatements.S_mo_513950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_513950.main := by
  intro R S A B _ _ _ _ _ _ _ _ _ _ _ _ θ
  funext x
  simp only [Function.comp_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]
  rfl
