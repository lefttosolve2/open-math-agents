import OMAStatements.S_mo_126366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_126366.main := by
  intro p a hp h
  exact Nat.ModEq.pow_card_sub_one_eq_one hp (by rwa [Nat.coprime_comm, hp.coprime_iff_not_dvd])
