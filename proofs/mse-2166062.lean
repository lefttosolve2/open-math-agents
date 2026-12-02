import OMAStatements.S_mse_2166062
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2166062.main := by
  haveI : NeZero 6 := ⟨by norm_num⟩
  refine (Nat.infinite_setOfPred_prime_and_eq_mod ((ZMod.isUnit_iff_coprime 5 6).mpr (by norm_num))).mono ?_
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  exact ⟨h1, (ZMod.natCast_eq_natCast_iff p 5 6).mp h2⟩
