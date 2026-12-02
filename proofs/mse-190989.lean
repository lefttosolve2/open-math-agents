import OMAStatements.S_mse_190989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_190989.main := by
  intro m hm hd
  refine (Nat.prime_iff_fac_equiv_neg_one (by omega)).mpr ?_
  have h0 : ((Nat.factorial (m - 1) + 1 : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0
