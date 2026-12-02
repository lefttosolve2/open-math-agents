import OMAStatements.S_mo_103196
import Mathlib

open Polynomial

theorem OMA.two0 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

theorem OMA.fmul (N : ℕ) : (X ^ N + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) * (X + 1)
    = X ^ (N+1) + X ^ N + X ^ 4 + 1 := by
  linear_combination (X^3 + X^2 + X) * OMA.two0

theorem OMA.gmul (N : ℕ) : (X ^ N + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) * (X + 1)
    = X ^ (N+1) + X ^ N + X ^ 5 + 1 := by
  linear_combination (X^4 + X^3 + X^2 + X) * OMA.two0

theorem OMA.s1 (N : ℕ) (hN : 6 ≤ N) : (X ^ (N+1) + X ^ N + X ^ 4 + 1 : (ZMod 2)[X]).support
    = {0, 4, N, N+1} := by
  ext k
  simp only [mem_support_iff, coeff_add, coeff_X_pow, coeff_one, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> first | (subst_vars; omega) | (simp_all; try omega) | omega | decide

theorem OMA.s2 (N : ℕ) (hN : 6 ≤ N) : (X ^ (N+1) + X ^ N + X ^ 5 + 1 : (ZMod 2)[X]).support
    = {0, 5, N, N+1} := by
  ext k
  simp only [mem_support_iff, coeff_add, coeff_X_pow, coeff_one, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> first | (subst_vars; omega) | (simp_all; try omega) | omega | decide

theorem OMA.s3 (N : ℕ) (hN : 6 ≤ N) : (X ^ N + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).support
    = {0, 1, 2, 3, N} := by
  ext k
  simp only [mem_support_iff, coeff_add, coeff_X_pow, coeff_X, coeff_one, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> first | (subst_vars; omega) | (simp_all; try omega) | omega | decide

theorem OMA.s4 (N : ℕ) (hN : 6 ≤ N) : (X ^ N + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).support
    = {0, 1, 2, 3, 4, N} := by
  ext k
  simp only [mem_support_iff, coeff_add, coeff_X_pow, coeff_X, coeff_one, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> first | (subst_vars; omega) | (simp_all; try omega) | omega | decide

theorem OMA.solution : type_of% @OMA.S_mo_103196.main := by
  intro N hN
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
    simp at this
  · simp only [OMA.S_mo_103196.weight, OMA.S_mo_103196.f, OMA.S_mo_103196.g]
    rw [OMA.fmul, OMA.gmul, OMA.s1 N hN, OMA.s2 N hN, OMA.s3 N hN, OMA.s4 N hN]
    rw [Finset.card_insert_of_notMem (by simp <;> omega), Finset.card_insert_of_notMem (by simp <;> omega),
      Finset.card_insert_of_notMem (by simp <;> omega), Finset.card_singleton]
    rw [Finset.card_insert_of_notMem (by simp <;> omega), Finset.card_insert_of_notMem (by simp <;> omega),
      Finset.card_insert_of_notMem (by simp <;> omega), Finset.card_singleton]
    rw [Finset.card_insert_of_notMem (by simp <;> omega), Finset.card_insert_of_notMem (by simp <;> omega),
      Finset.card_insert_of_notMem (by simp <;> omega), Finset.card_insert_of_notMem (by simp <;> omega),
      Finset.card_singleton]
    rw [Finset.card_insert_of_notMem (by simp <;> omega), Finset.card_insert_of_notMem (by simp <;> omega),
      Finset.card_insert_of_notMem (by simp <;> omega), Finset.card_insert_of_notMem (by simp <;> omega),
      Finset.card_insert_of_notMem (by simp <;> omega), Finset.card_singleton]
    omega
