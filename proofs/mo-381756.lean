import OMAStatements.S_mo_381756
import Mathlib

-- Problem: p-adic valuation of forest chromatic coefficients (MathOverflow 381756)
-- The coefficient of X^(c + (n - k)) in X^c (X - 1)^n is (-1)^k C(n, n - k) = (-1)^k C(n, k)
-- (coeff_X_pow_mul, coeff_X_add_C_pow), and Kummer's theorem in Mathlib (padicValNat_choose)
-- counts the carries.

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_381756.main := by
  intro p n c k b hp hk hb
  have : Fact p.Prime := ⟨hp⟩
  have hcoef : (OMA.S_mo_381756.forestChromatic c n).coeff (c + (n - k)) =
      (-1 : ℤ) ^ k * (n.choose k : ℤ) := by
    unfold OMA.S_mo_381756.forestChromatic
    rw [add_comm c, coeff_X_pow_mul, sub_eq_add_neg, ← C_1, ← C_neg, coeff_X_add_C_pow,
      Nat.choose_symm hk]
    congr 2
    omega
  rw [hcoef, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
    Int.natAbs_natCast]
  exact padicValNat_choose hk hb
