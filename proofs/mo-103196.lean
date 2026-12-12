import OMAStatements.S_mo_103196
import Mathlib

open OMA.S_mo_103196 Polynomial

theorem wsum (s : Finset ℕ) : (∑ e ∈ s, (X : (ZMod 2)[X]) ^ e).support = s := by
  ext m
  simp [Polynomial.finset_sum_coeff, coeff_X_pow]

theorem OMA.solution : type_of% @OMA.S_mo_103196.main := by
  intro N hN
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero
  refine ⟨X_add_C_ne_zero 1, ?_⟩
  have ef : f N = ∑ e ∈ ({N, 3, 2, 1, 0} : Finset ℕ), (X : (ZMod 2)[X]) ^ e := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [f]; ring
  have eg : g N = ∑ e ∈ ({N, 4, 3, 2, 1, 0} : Finset ℕ), (X : (ZMod 2)[X]) ^ e := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [g]; ring
  have ef2 : f N * (X + 1) = ∑ e ∈ ({N + 1, N, 4, 0} : Finset ℕ), (X : (ZMod 2)[X]) ^ e := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [f, pow_zero]
    linear_combination (X ^ 3 + X ^ 2 + X : (ZMod 2)[X]) * h2
  have eg2 : g N * (X + 1) = ∑ e ∈ ({N + 1, N, 5, 0} : Finset ℕ), (X : (ZMod 2)[X]) ^ e := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [g, pow_zero]
    linear_combination (X ^ 4 + X ^ 3 + X ^ 2 + X : (ZMod 2)[X]) * h2
  have a1 : N ≠ 4 := by omega
  have a2 : N ≠ 3 := by omega
  have a3 : N ≠ 2 := by omega
  have a4 : N ≠ 1 := by omega
  have a5 : N ≠ 0 := by omega
  have a6 : N ≠ 5 := by omega
  have a7 : N + 1 ≠ 4 := by omega
  have a8 : N + 1 ≠ 5 := by omega
  have c1 : ({N + 1, N, 4, 0} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [a7]), Finset.card_insert_of_notMem (by simp [a1, a5]),
      Finset.card_insert_of_notMem (by simp)]
    simp
  have c2 : ({N + 1, N, 5, 0} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [a8]), Finset.card_insert_of_notMem (by simp [a6, a5]),
      Finset.card_insert_of_notMem (by simp)]
    simp
  have c3 : ({N, 3, 2, 1, 0} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [a2, a3, a4, a5])]
    simp
  have c4 : ({N, 4, 3, 2, 1, 0} : Finset ℕ).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [a1, a2, a3, a4, a5])]
    simp
  rw [weight, weight, weight, weight, ef2, eg2, ef, eg, wsum, wsum, wsum, wsum, c1, c2, c3, c4]
  norm_num
