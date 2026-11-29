import OMAStatements.S_mo_381756
import Mathlib

open OMA.S_mo_381756

theorem OMA.solution : type_of% @OMA.S_mo_381756.main := by
  intro p n c k b hp hk hb
  haveI := Fact.mk hp
  have hc : (forestChromatic c n).coeff (c + (n - k)) = (-1 : ℤ) ^ (n - (n - k)) * (n.choose (n - k) : ℤ) := by
    unfold forestChromatic
    rw [add_comm c, Polynomial.coeff_X_pow_mul, sub_eq_add_neg, ← Polynomial.C_1, ← Polynomial.C_neg,
      Polynomial.coeff_X_add_C_pow]
  rw [hc, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
    Int.natAbs_natCast, Nat.choose_symm hk]
  exact padicValNat_choose hk hb
