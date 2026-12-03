import OMAStatements.S_mo_393468
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_393468.main := by
  intro K _ _ d A Q p hp hp0
  refine le_trans ?_ (MvPolynomial.schwartz_zippel_sup_sum hp0 A)
  gcongr with x hx
  exact fun h => h p hp
