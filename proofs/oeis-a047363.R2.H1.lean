import OMAReductions.R_oeis_a047363_R2
import Mathlib.Tactic
import Mathlib.FieldTheory.KummerPolynomial
-- Step oeis-a047363.R2.H1: hypothesis H1 of reduction oeis-a047363.R2
-- Credit: @ehsanmok
-- A rational cube root of an integer is an integer (its denominator cubed is 1), so for a non-cube c
-- no rational b has b ^ 3 = c or b ^ 3 = -c; X_pow_sub_C_irreducible_of_prime (p = 3) gives both
-- irreducibilities.

namespace OMA.Aoeis_a047363H1

open Polynomial

theorem no_rat_cube (c : ℕ) (hc : 0 < c) (hnc : ∀ k : ℕ, c ≠ k ^ 3) (b : ℚ) : b ^ 3 ≠ (c : ℚ) := by
  intro hb
  have hden : b.den ^ 3 = 1 := by
    rw [← Rat.den_pow, hb]
    exact Rat.den_natCast c
  have hd1 : b.den = 1 := by
    simpa using hden
  have hbint : (b.num : ℚ) = b := Rat.coe_int_num_of_den_eq_one hd1
  have hz : b.num ^ 3 = (c : ℤ) := by
    have : ((b.num ^ 3 : ℤ) : ℚ) = ((c : ℤ) : ℚ) := by
      push_cast
      rw [hbint, hb]
    exact_mod_cast this
  apply hnc b.num.natAbs
  have := congrArg Int.natAbs hz
  rw [Int.natAbs_pow] at this
  simpa using this.symm

end OMA.Aoeis_a047363H1

open Polynomial OMA.Aoeis_a047363H1

theorem OMA.solution : OMA.R_oeis_a047363_R2.H1 := by
  intro c hc hnc
  constructor
  · exact X_pow_sub_C_irreducible_of_prime Nat.prime_three (no_rat_cube c hc hnc)
  · have h : (X : ℚ[X]) ^ 3 + C (c : ℚ) = X ^ 3 - C (-(c : ℚ)) := by
      rw [C_neg, sub_neg_eq_add]
    rw [h]
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_three fun b hb => ?_
    exact no_rat_cube c hc hnc (-b) (by rw [neg_pow, hb]; norm_num)
