import OMAStatements.S_arxiv_2010_07521
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_07521.main := by
  intro n k hk
  have hpoly : ((X - 1 : ℤ[X]) ^ n * (X + 1 : ℤ[X]) ^ n).coeff (2 * (n - k)) =
      ((X ^ 2 - 1 : ℤ[X]) ^ n).coeff (2 * (n - k)) := by
    rw [← mul_pow]
    congr 2
    ring
  have hsub : ∀ j : ℕ, ((X - 1 : ℤ[X]) ^ n).coeff j = (-1 : ℤ) ^ (n - j) * (n.choose j : ℤ) := by
    intro j
    rw [sub_eq_add_neg, add_pow]
    simp only [finsetSum_coeff]
    have hterm : ∀ m ∈ Finset.range (n + 1),
        (X ^ m * (-1 : ℤ[X]) ^ (n - m) * (n.choose m : ℤ[X])).coeff j =
          if m = j then (-1 : ℤ) ^ (n - m) * (n.choose m : ℤ) else 0 := by
      intro m _
      have hneg : (-1 : ℤ[X]) ^ (n - m) = C ((-1 : ℤ) ^ (n - m)) := by simp
      have hch : (n.choose m : ℤ[X]) = C (n.choose m : ℤ) := by simp
      rw [hneg, hch, mul_assoc, ← map_mul, mul_comm, coeff_C_mul_X_pow]
      by_cases h : j = m
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hj
    · rfl
    · have : n < j := by rw [Finset.mem_range] at hj; omega
      simp [Nat.choose_eq_zero_of_lt this]
  have hadd : ∀ j : ℕ, ((X + 1 : ℤ[X]) ^ n).coeff j = (n.choose j : ℤ) := by
    intro j
    rw [add_pow]
    simp only [finsetSum_coeff, one_pow, mul_one]
    have hterm : ∀ m ∈ Finset.range (n + 1),
        (X ^ m * (n.choose m : ℤ[X])).coeff j = if m = j then (n.choose m : ℤ) else 0 := by
      intro m _
      have hch : (n.choose m : ℤ[X]) = C (n.choose m : ℤ) := by simp
      rw [hch, mul_comm, coeff_C_mul_X_pow]
      by_cases h : j = m
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hj
    · rfl
    · have : n < j := by rw [Finset.mem_range] at hj; omega
      simp [Nat.choose_eq_zero_of_lt this]
  have hrhs : ((X ^ 2 - 1 : ℤ[X]) ^ n).coeff (2 * (n - k)) = (-1 : ℤ) ^ k * (n.choose k : ℤ) := by
    rw [sub_eq_add_neg, add_pow]
    simp only [finsetSum_coeff]
    have hterm : ∀ m ∈ Finset.range (n + 1),
        ((X ^ 2 : ℤ[X]) ^ m * (-1 : ℤ[X]) ^ (n - m) * (n.choose m : ℤ[X])).coeff (2 * (n - k)) =
          if m = n - k then (-1 : ℤ) ^ (n - m) * (n.choose m : ℤ) else 0 := by
      intro m _
      have hneg : (-1 : ℤ[X]) ^ (n - m) = C ((-1 : ℤ) ^ (n - m)) := by simp
      have hch : (n.choose m : ℤ[X]) = C (n.choose m : ℤ) := by simp
      rw [← pow_mul, hneg, hch, mul_assoc, ← map_mul, mul_comm, coeff_C_mul_X_pow]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : n - k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [if_pos hmem, Nat.sub_sub_self hk, Nat.choose_symm hk]
  rw [coeff_mul] at hpoly
  simp_rw [hsub, hadd] at hpoly
  rw [hrhs] at hpoly
  simpa [mul_assoc] using hpoly
