import OMAStatements.S_mo_78215
import Mathlib

open OMA.S_mo_78215

theorem OMA.pf78215 (a b : ℕ) (ha : a.Prime) (hb : b.Prime) :
    (a * b).primeFactors = {a} ∪ {b} := by
  rw [Nat.primeFactors_mul ha.ne_zero hb.ne_zero, ha.primeFactors, hb.primeFactors]

theorem OMA.solution : type_of% @OMA.S_mo_78215.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold stepMinus
    rw [show (∏ p ∈ ({5, 7} : Finset ℕ), p) - 1 = 2 * 17 by decide,
      OMA.pf78215 2 17 (by norm_num) (by norm_num)]
    decide
  · unfold stepMinus
    rw [show (∏ p ∈ ({2, 5, 7, 17} : Finset ℕ), p) - 1 = 29 * 41 by decide,
      OMA.pf78215 29 41 (by norm_num) (by norm_num)]
    decide
  · unfold stepMinus
    rw [show (∏ p ∈ ({5, 11} : Finset ℕ), p) - 1 = 2 * 3 ^ 3 by decide,
      Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) (by norm_num)]
    decide
  · unfold stepMinus
    rw [show (∏ p ∈ ({2, 3, 5, 11} : Finset ℕ), p) - 1 = 7 * 47 by decide,
      OMA.pf78215 7 47 (by norm_num) (by norm_num)]
    decide
  · unfold stepMinus
    rw [show (∏ p ∈ ({2, 3, 5, 7, 11, 47} : Finset ℕ), p) - 1 = 151 * 719 by decide,
      OMA.pf78215 151 719 (by norm_num) (by norm_num)]
    decide
  · intro h
    have h67 : 67 ∈ stepMinus {2, 3, 5, 7, 11, 47, 151, 719} := by
      rw [h]
      decide
    unfold stepMinus at h67
    rcases Finset.mem_union.1 h67 with h1 | h1
    · revert h1
      decide
    · have h2 := (Nat.mem_primeFactors.1 h1).2.1
      rw [show (∏ p ∈ ({2, 3, 5, 7, 11, 47, 151, 719} : Finset ℕ), p) - 1 = 11787336329 by
        decide +kernel] at h2
      revert h2
      decide +kernel
  · unfold stepPlus
    rw [show (∏ p ∈ ({2, 3, 5, 7, 11, 47, 151, 719} : Finset ℕ), p) + 1
        = (67 * 79) * (1249 * 1783) by decide +kernel,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      OMA.pf78215 67 79 (by norm_num) (by norm_num),
      OMA.pf78215 1249 1783 (by norm_num) (by norm_num)]
    decide
