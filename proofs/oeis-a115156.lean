import OMAStatements.S_oeis_a115156
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
The number with `n` binary ones and no zeros is below `2^n`.
Every prime factor contributes at least two. Appending zero
digits preserves the binary weight and contributes one factor of two per digit.
-/

open OMA.S_oeis_a115156 ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_oeis_a115156.main := by
  intro n hn
  let digits := List.replicate n 1
  let r := Nat.ofDigits 2 digits
  have hd (i : ℕ) (hi : i ∈ digits) : i < 2 := by
    rw [List.eq_of_mem_replicate hi]
    decide
  have hdigits : Nat.digits 2 r = digits :=
    Nat.digits_ofDigits 2 (by decide) digits hd fun h => by
      rw [List.eq_of_mem_replicate (List.getLast_mem h)]
      decide
  have hr : 0 < r := by
    by_contra! hz
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hz
    have hlen := congrArg List.length hdigits
    simp [hr0, digits] at hlen
    omega
  have hsize : r < 2 ^ n := by
    simpa [digits] using Nat.ofDigits_lt_base_pow_length (by decide : 1 < (2 : ℕ)) hd
  have hfactor : 2 ^ cardFactors r ≤ r := by
    calc
      2 ^ cardFactors r = 2 ^ r.primeFactorsList.length := rfl
      _ ≤ r.primeFactorsList.prod :=
        List.pow_card_le_prod _ _ fun _ hp => (Nat.prime_of_mem_primeFactorsList hp).two_le
      _ = r := Nat.prod_primeFactorsList hr.ne'
  have hcount : cardFactors r ≤ n :=
    (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp (hfactor.trans hsize.le)
  let k := n - cardFactors r
  refine ⟨2 ^ k * r, ?_, ?_⟩
  · simp [s2, Nat.digits_base_pow_mul (by decide : 1 < (2 : ℕ)) hr, hdigits, digits]
  · rw [cardFactors_mul (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hr.ne',
      cardFactors_apply_prime_pow Nat.prime_two]
    exact Nat.sub_add_cancel hcount
