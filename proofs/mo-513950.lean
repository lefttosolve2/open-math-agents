import OMAStatements.S_mo_513950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_513950.main := by
  intro R S A B _ _ _ _ _ _ _ _ _ _ _ _ θ
  funext x
  simp [KaehlerDifferential.tensorKaehlerEquiv_tmul_D]
