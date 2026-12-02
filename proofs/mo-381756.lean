import OMAStatements.S_mo_381756
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381756.main := by
  intro p n c k b hp hkn hb
  have := Fact.mk hp
  have h1 : (OMA.S_mo_381756.forestChromatic c n).coeff (c + (n - k)) =
      (-1) ^ (n - (n - k)) * (n.choose (n - k) : ℤ) := by
    unfold OMA.S_mo_381756.forestChromatic
    rw [Polynomial.coeff_X_pow_mul', if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      sub_eq_add_neg, ← Polynomial.C_1, ← Polynomial.C_neg, Polynomial.coeff_X_add_C_pow]
  rw [h1, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
    Int.natAbs_natCast, Nat.choose_symm hkn]
  exact padicValNat_choose hkn hb
