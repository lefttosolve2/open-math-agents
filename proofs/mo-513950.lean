import OMAStatements.S_mo_513950

open OMA.S_mo_513950

namespace OMA.P_mo_513950
end OMA.P_mo_513950

theorem OMA.solution : type_of% @OMA.S_mo_513950.main := by
  intro R S A B _ _ _ _ _ _ _ _ _ _ _ _ θ
  funext x
  simp [KaehlerDifferential.tensorKaehlerEquiv_tmul_D]
