import OMAStatements.S_mo_78215
import Mathlib

open Finset OMA.S_mo_78215

namespace OMA.X_mo_78215

private theorem factors_pair (a b : ℕ) (ha : a.Prime) (hb : b.Prime) :
    (a*b).primeFactors = {a,b} := by
  rw [Nat.primeFactors_mul ha.ne_zero hb.ne_zero, ha.primeFactors, hb.primeFactors]
  ext x
  simp

end OMA.X_mo_78215

open OMA.X_mo_78215

theorem OMA.solution : type_of% @OMA.S_mo_78215.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : (∏ p ∈ ({5,7} : Finset ℕ), p) - 1 = 2 * 17 := by decide
    rw [stepMinus, h, factors_pair _ _ (by decide) (by decide)]
    decide
  · have h : (∏ p ∈ ({2,5,7,17} : Finset ℕ), p) - 1 = 29 * 41 := by decide
    rw [stepMinus, h, factors_pair _ _ (by decide) (by decide)]
    decide
  · have h : (∏ p ∈ ({5,11} : Finset ℕ), p) - 1 = 2 * (3 * (3 * 3)) := by decide
    rw [stepMinus, h, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      factors_pair 3 3 (by decide) (by decide),
      (show Nat.Prime 2 by decide).primeFactors, (show Nat.Prime 3 by decide).primeFactors]
    decide
  · have h : (∏ p ∈ ({2,3,5,11} : Finset ℕ), p) - 1 = 7 * 47 := by decide
    rw [stepMinus, h, factors_pair _ _ (by decide) (by decide)]
    decide
  · have h : (∏ p ∈ ({2,3,5,7,11,47} : Finset ℕ), p) - 1 = 151 * 719 := by decide
    rw [stepMinus, h, factors_pair 151 719 (by norm_num) (by norm_num)]
    decide
  · intro he
    have hm : 67 ∈ stepMinus {2,3,5,7,11,47,151,719} := he.symm ▸ (by decide)
    rw [stepMinus, mem_union] at hm
    rcases hm with hm | hm
    · exact (by decide : 67 ∉ ({2,3,5,7,11,47,151,719} : Finset ℕ)) hm
    · exact (by decide : ¬ 67 ∣ (∏ p ∈ ({2,3,5,7,11,47,151,719} : Finset ℕ), p) - 1)
        (Nat.dvd_of_mem_primeFactors hm)
  · have h : (∏ p ∈ ({2,3,5,7,11,47,151,719} : Finset ℕ), p) + 1 =
        (67 * 79) * (1249 * 1783) := by decide
    rw [stepPlus, h, Nat.primeFactors_mul (by decide) (by decide),
      factors_pair 67 79 (by norm_num) (by norm_num), factors_pair 1249 1783 (by norm_num) (by norm_num)]
    decide
