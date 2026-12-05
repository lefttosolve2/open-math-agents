import OMAStatements.S_mo_431986
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431986.main := by
  intro E F _ _ _ _ f U c hU hO hd hc hm x hx
  exact Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hU hO hd hc hm hx
