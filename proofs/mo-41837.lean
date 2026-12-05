import OMAStatements.S_mo_41837
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41837.main) := by
  intro h
  have q := h 1 2 1 [] 2 (by simp) (by norm_num) (by
    norm_num [OMA.S_mo_41837.winningOpeningBid, OMA.S_mo_41837.resolveBid,
      OMA.S_mo_41837.canForceWin])
  norm_num at q
