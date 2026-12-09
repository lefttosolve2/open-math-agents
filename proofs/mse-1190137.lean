import OMAStatements.S_mse_1190137
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1190137.main := by
  have e := ZMod.chineseRemainder (show Nat.Coprime 3 4 by norm_num)
  exact isAddCyclic_of_surjective e e.surjective
