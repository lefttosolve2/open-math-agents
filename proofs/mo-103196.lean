import OMAStatements.S_mo_103196

open Polynomial
open OMA.S_mo_103196

private theorem supp_f (N : ℕ) (hN : 6 ≤ N) :
    (f N).support = {N, 3, 2, 1, 0} := by
  ext i
  simp only [f, Polynomial.mem_support_iff, coeff_add, coeff_X_pow, coeff_X, coeff_one,
    Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> first | omega | (simp_all <;> omega)

private theorem supp_g (N : ℕ) (hN : 6 ≤ N) :
    (g N).support = {N, 4, 3, 2, 1, 0} := by
  ext i
  simp only [g, Polynomial.mem_support_iff, coeff_add, coeff_X_pow, coeff_X, coeff_one,
    Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> first | omega | (simp_all <;> omega)

private theorem mul_f (N : ℕ) : f N * (X + 1) =
    (X : (ZMod 2)[X]) ^ (N+1) + X ^ N + X ^ 4 + 1 := by
  unfold f
  rw [pow_succ]
  have h : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero ((ZMod 2)[X]) 2
  linear_combination (X^3 + X^2 + X) * h

private theorem mul_g (N : ℕ) : g N * (X + 1) =
    (X : (ZMod 2)[X]) ^ (N+1) + X ^ N + X ^ 5 + 1 := by
  unfold g
  rw [pow_succ]
  have h : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero ((ZMod 2)[X]) 2
  linear_combination (X^4 + X^3 + X^2 + X) * h

private theorem supp_mul (N k : ℕ) (hk : 0 < k) (hN : k < N) :
    ((X : (ZMod 2)[X]) ^ (N+1) + X ^ N + X ^ k + 1).support = {N+1, N, k, 0} := by
  ext i
  simp only [Polynomial.mem_support_iff, coeff_add, coeff_X_pow, coeff_one,
    Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> first | omega | (simp_all <;> omega)

theorem OMA.solution : type_of% @OMA.S_mo_103196.main := by
  intro N hN
  constructor
  · intro h
    have hh := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) h
    simpa [coeff_add, coeff_X, coeff_one] using hh
  · unfold weight
    rw [supp_f N hN, supp_g N hN, mul_f, mul_g,
      supp_mul N 4 (by omega) (by omega), supp_mul N 5 (by omega) (by omega)]
    simp [Finset.card_insert_of_notMem, show N ≠ 0 by omega, show N ≠ 1 by omega,
      show N ≠ 2 by omega, show N ≠ 3 by omega, show N ≠ 4 by omega,
      show N ≠ 5 by omega, show N+1 ≠ 4 by omega, show N+1 ≠ 5 by omega]
