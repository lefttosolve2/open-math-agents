import OMAStatements.S_oeis_a388275
import Mathlib

namespace OMA.A388275Disproof

open OMA.S_oeis_a388275

private lemma p3 : Nat.Prime 3 := by decide
private lemma p7 : Nat.Prime 7 := by decide
private lemma p13 : Nat.Prime 13 := by decide
private lemma p29 : Nat.Prime 29 := by decide
private lemma p31 : Nat.Prime 31 := by decide
private lemma p37 : Nat.Prime 37 := by decide
private lemma p67 : Nat.Prime 67 := by decide

private def K : ℕ := 29 ^ 2 * 37 ^ 2 * 67 ^ 2
private def S : ℕ := 3 ^ 2 * 7 ^ 3 * 13 * 31 * 67 ^ 2

private lemma sigma_K : ArithmeticFunction.sigma 1 K = S := by
  have h1 : Nat.Coprime (29 ^ 2 * 37 ^ 2) (67 ^ 2) := by decide
  have h2 : Nat.Coprime (29 ^ 2) (37 ^ 2) := by decide
  have hs := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  rw [K, hs.map_mul_of_coprime h1, hs.map_mul_of_coprime h2]
  have s29 : ArithmeticFunction.sigma 1 (29 ^ 2) = 1 + 29 + 29 ^ 2 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow p29]
    norm_num [Finset.sum_range_succ]
  have s37 : ArithmeticFunction.sigma 1 (37 ^ 2) = 1 + 37 + 37 ^ 2 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow p37]
    norm_num [Finset.sum_range_succ]
  have s67 : ArithmeticFunction.sigma 1 (67 ^ 2) = 1 + 67 + 67 ^ 2 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow p67]
    norm_num [Finset.sum_range_succ]
  rw [s29, s37, s67, S]
  norm_num

private lemma pf_K : K.primeFactors = {29, 37, 67} := by
  rw [K, Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_pow 29 (by decide), Nat.primeFactors_pow 37 (by decide),
    Nat.primeFactors_pow 67 (by decide),
    p29.primeFactors, p37.primeFactors, p67.primeFactors]
  ext x; simp

private lemma pf_S : S.primeFactors = {3, 7, 13, 31, 67} := by
  rw [S, Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_mul (by positivity) (by positivity),
    Nat.primeFactors_pow 3 (by decide), Nat.primeFactors_pow 7 (by decide),
    Nat.primeFactors_pow 67 (by decide),
    p3.primeFactors, p7.primeFactors, p13.primeFactors, p31.primeFactors, p67.primeFactors]
  ext x; simp

private lemma fac_K_67 : K.factorization 67 = 2 := by
  rw [K, Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
    p29.factorization, p37.factorization, p67.factorization]
  simp

private lemma fac_S_67 : S.factorization 67 = 2 := by
  rw [S, Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
    p3.factorization, p7.factorization, p13.factorization, p31.factorization, p67.factorization]
  simp

private lemma P_K : P K = 67 := by
  rw [P, pf_K]; decide

private lemma P_S : P S = 67 := by
  rw [P, pf_S]; decide

private lemma powerful_K : Powerful K := by
  refine ⟨by rw [K]; norm_num, ?_⟩
  intro p hp hpk
  have hmem : p ∈ K.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpk, by rw [K]; positivity⟩
  rw [pf_K] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact ⟨37 ^ 2 * 67 ^ 2, by rw [K]; ring⟩
  · exact ⟨29 ^ 2 * 67 ^ 2, by rw [K]; ring⟩
  · exact ⟨29 ^ 2 * 37 ^ 2, by rw [K]; ring⟩

private lemma inSeq_K : InSeq K := by
  refine ⟨by rw [K]; norm_num, ?_⟩
  rw [sigma_K, lpp, lpp, P_S, P_K, fac_S_67, fac_K_67]

theorem result : ¬ (type_of% @OMA.S_oeis_a388275.main) := by
  intro h
  have h1 := h K inSeq_K powerful_K
  rw [K] at h1
  norm_num at h1

end OMA.A388275Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a388275.main) :=
  OMA.A388275Disproof.result
