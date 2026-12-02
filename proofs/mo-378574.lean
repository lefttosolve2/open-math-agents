import OMAStatements.S_mo_378574
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_378574.main :=
  fun _ hs _ => riemannZeta_ne_zero_of_one_le_re hs
