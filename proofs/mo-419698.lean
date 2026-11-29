import OMAStatements.S_mo_419698
import Mathlib

open OMA.S_mo_419698

namespace OMA.S_mo_419698.Aux

lemma f1 : f 1 = 1 := by decide +kernel
lemma f2 : f 2 = 2 := by decide +kernel
lemma f3 : f 3 = 2 := by decide +kernel
lemma f4 : f 4 = 8 := by decide +kernel
lemma f5 : f 5 = 8 := by decide +kernel
lemma f6 : f 6 = 16 := by decide +kernel

end OMA.S_mo_419698.Aux

theorem OMA.solution : type_of% @OMA.S_mo_419698.main :=
  ⟨OMA.S_mo_419698.Aux.f1, OMA.S_mo_419698.Aux.f2, OMA.S_mo_419698.Aux.f3,
   OMA.S_mo_419698.Aux.f4, OMA.S_mo_419698.Aux.f5, OMA.S_mo_419698.Aux.f6⟩
