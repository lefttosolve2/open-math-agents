import OMAStatements.S_mse_536647
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_536647.main := by
  exact ⟨(ZMod.chineseRemainder (by decide : Nat.Coprime 3 4)).symm.toAddEquiv⟩
