import OMAStatements.S_mo_78215
import Mathlib

open OMA.S_mo_78215

private lemma primeFactors_mul_prime {p n : ℕ} (hp : Nat.Prime p) (hn : n ≠ 0) :
    (p * n).primeFactors = insert p n.primeFactors := by
  rw [Nat.primeFactors_mul hp.ne_zero hn, hp.primeFactors, Finset.singleton_union]

private lemma prime_2 : Nat.Prime 2 := by norm_num
private lemma prime_3 : Nat.Prime 3 := by norm_num
private lemma prime_7 : Nat.Prime 7 := by norm_num
private lemma prime_17 : Nat.Prime 17 := by norm_num
private lemma prime_29 : Nat.Prime 29 := by norm_num
private lemma prime_41 : Nat.Prime 41 := by norm_num
private lemma prime_47 : Nat.Prime 47 := by norm_num
private lemma prime_67 : Nat.Prime 67 := by norm_num
private lemma prime_79 : Nat.Prime 79 := by norm_num
private lemma prime_151 : Nat.Prime 151 := by norm_num
private lemma prime_719 : Nat.Prime 719 := by norm_num
private lemma prime_1249 : Nat.Prime 1249 := by norm_num
private lemma prime_1783 : Nat.Prime 1783 := by norm_num

private lemma step1 : stepMinus {5, 7} = {2, 5, 7, 17} := by
  unfold stepMinus
  have hprod : (∏ p ∈ ({5, 7} : Finset ℕ), p) - 1 = 2 * 17 := by decide
  rw [hprod, primeFactors_mul_prime prime_2 (by norm_num), prime_17.primeFactors]
  decide

private lemma step2 : stepMinus {2, 5, 7, 17} = {2, 5, 7, 17, 29, 41} := by
  unfold stepMinus
  have hprod : (∏ p ∈ ({2, 5, 7, 17} : Finset ℕ), p) - 1 = 29 * 41 := by decide
  rw [hprod, primeFactors_mul_prime prime_29 (by norm_num), prime_41.primeFactors]
  decide

private lemma step3 : stepMinus {5, 11} = {2, 3, 5, 11} := by
  unfold stepMinus
  have hprod : (∏ p ∈ ({5, 11} : Finset ℕ), p) - 1 = 2 * 3 ^ 3 := by decide
  rw [hprod, primeFactors_mul_prime prime_2 (by norm_num), Nat.primeFactors_pow 3 (by norm_num),
    prime_3.primeFactors]
  decide

private lemma step4 : stepMinus {2, 3, 5, 11} = {2, 3, 5, 7, 11, 47} := by
  unfold stepMinus
  have hprod : (∏ p ∈ ({2, 3, 5, 11} : Finset ℕ), p) - 1 = 7 * 47 := by decide
  rw [hprod, primeFactors_mul_prime prime_7 (by norm_num), prime_47.primeFactors]
  decide

private lemma step5 : stepMinus {2, 3, 5, 7, 11, 47} = {2, 3, 5, 7, 11, 47, 151, 719} := by
  unfold stepMinus
  have hprod : (∏ p ∈ ({2, 3, 5, 7, 11, 47} : Finset ℕ), p) - 1 = 151 * 719 := by decide
  rw [hprod, primeFactors_mul_prime prime_151 (by norm_num), prime_719.primeFactors]
  decide

private lemma step6 :
    stepMinus {2, 3, 5, 7, 11, 47, 151, 719} ≠
      {2, 3, 5, 7, 11, 47, 67, 79, 151, 719, 1249, 1783} := by
  intro h
  have hmem : (67 : ℕ) ∈ stepMinus {2, 3, 5, 7, 11, 47, 151, 719} := by
    rw [h]
    decide
  unfold stepMinus at hmem
  rw [Finset.mem_union] at hmem
  rcases hmem with hmem | hmem
  · exact absurd hmem (by decide)
  · have hdvd : 67 ∣ (∏ p ∈ ({2, 3, 5, 7, 11, 47, 151, 719} : Finset ℕ), p) - 1 :=
      Nat.dvd_of_mem_primeFactors hmem
    have hndvd : ¬ (67 ∣ (∏ p ∈ ({2, 3, 5, 7, 11, 47, 151, 719} : Finset ℕ), p) - 1) := by
      decide
    exact hndvd hdvd

private lemma step7 :
    stepPlus {2, 3, 5, 7, 11, 47, 151, 719} =
      {2, 3, 5, 7, 11, 47, 67, 79, 151, 719, 1249, 1783} := by
  unfold stepPlus
  have hprod :
      (∏ p ∈ ({2, 3, 5, 7, 11, 47, 151, 719} : Finset ℕ), p) + 1 = 67 * (79 * (1249 * 1783)) := by
    decide
  rw [hprod, primeFactors_mul_prime prime_67 (by norm_num),
    primeFactors_mul_prime prime_79 (by norm_num),
    primeFactors_mul_prime prime_1249 (by norm_num),
    prime_1783.primeFactors]
  decide

theorem OMA.solution : type_of% @OMA.S_mo_78215.main :=
  ⟨step1, step2, step3, step4, step5, step6, step7⟩
