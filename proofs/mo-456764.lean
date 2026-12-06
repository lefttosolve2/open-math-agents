import OMAStatements.S_mo_456764
import Mathlib

/-!
# Proof of mo-456764

Evaluates `bernoulli 2 = 1 / 6` and `bernoulli 4 = -1 / 30` (via `bernoulli_two` and
`bernoulli_four`), and proves the integrality of `a ^ 2 * (a ^ 2 - 1) / 12` (case `k = 1`)
and `-a ^ 3 * (a ^ 4 - 1) / 120` (case `k = 2`) for all `a : ℤ` by modular case
splitting modulo `12` and `120` (or via `4`, `3`, `8`, `5`).
-/

open OMA.S_mo_456764

private lemma dvd_12_sq_mul_sq_sub_one (a : ℤ) : (12 : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) := by
  have h4 : (4 : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) := by
    rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k ^ 2 * ((k + k) ^ 2 - 1), by ring⟩
    · exact ⟨(2 * k + 1) ^ 2 * (k * (k + 1)), by ring⟩
  have h3 : (3 : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) := by
    have hm : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hm with h | h | h
    · obtain ⟨k, rfl⟩ : ∃ k, a = 3 * k := ⟨a / 3, by omega⟩
      exact ⟨3 * k ^ 2 * (9 * k ^ 2 - 1), by ring⟩
    · obtain ⟨k, rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
      exact ⟨(3 * k + 1) ^ 2 * (3 * k ^ 2 + 2 * k), by ring⟩
    · obtain ⟨k, rfl⟩ : ∃ k, a = 3 * k + 2 := ⟨a / 3, by omega⟩
      exact ⟨(3 * k + 2) ^ 2 * (3 * k ^ 2 + 4 * k + 1), by ring⟩
  exact (by decide : IsCoprime (4 : ℤ) 3).mul_dvd h4 h3

private lemma dvd_120_cube_mul_pow4_sub_one (a : ℤ) : (120 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
  have h8 : (8 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
    rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k ^ 3 * ((2 * k) ^ 4 - 1), by ring⟩
    · exact ⟨(2 * k + 1) ^ 3 * (2 * k ^ 4 + 4 * k ^ 3 + 3 * k ^ 2 + k), by ring⟩
  have h3 : (3 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
    have hm : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hm with h | h | h
    · obtain ⟨k, rfl⟩ : ∃ k, a = 3 * k := ⟨a / 3, by omega⟩
      exact ⟨9 * k ^ 3 * ((3 * k) ^ 4 - 1), by ring⟩
    · obtain ⟨k, rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
      exact dvd_mul_of_dvd_right ⟨27 * k ^ 4 + 36 * k ^ 3 + 18 * k ^ 2 + 4 * k, by ring⟩ _
    · obtain ⟨k, rfl⟩ : ∃ k, a = 3 * k + 2 := ⟨a / 3, by omega⟩
      exact dvd_mul_of_dvd_right ⟨27 * k ^ 4 + 72 * k ^ 3 + 72 * k ^ 2 + 32 * k + 5, by ring⟩ _
  have h5 : (5 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
    have hm : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    rcases hm with h | h | h | h | h
    · obtain ⟨k, rfl⟩ : ∃ k, a = 5 * k := ⟨a / 5, by omega⟩
      exact ⟨25 * k ^ 3 * ((5 * k) ^ 4 - 1), by ring⟩
    · obtain ⟨k, rfl⟩ : ∃ k, a = 5 * k + 1 := ⟨a / 5, by omega⟩
      exact dvd_mul_of_dvd_right ⟨125 * k ^ 4 + 100 * k ^ 3 + 30 * k ^ 2 + 4 * k, by ring⟩ _
    · obtain ⟨k, rfl⟩ : ∃ k, a = 5 * k + 2 := ⟨a / 5, by omega⟩
      exact dvd_mul_of_dvd_right ⟨125 * k ^ 4 + 200 * k ^ 3 + 120 * k ^ 2 + 32 * k + 3, by ring⟩ _
    · obtain ⟨k, rfl⟩ : ∃ k, a = 5 * k + 3 := ⟨a / 5, by omega⟩
      exact dvd_mul_of_dvd_right ⟨125 * k ^ 4 + 300 * k ^ 3 + 270 * k ^ 2 + 108 * k + 16, by ring⟩ _
    · obtain ⟨k, rfl⟩ : ∃ k, a = 5 * k + 4 := ⟨a / 5, by omega⟩
      exact dvd_mul_of_dvd_right ⟨125 * k ^ 4 + 400 * k ^ 3 + 480 * k ^ 2 + 256 * k + 51, by ring⟩ _
  have h24 : (24 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) :=
    (by decide : IsCoprime (8 : ℤ) 3).mul_dvd h8 h3
  exact (by decide : IsCoprime (24 : ℤ) 5).mul_dvd h24 h5

theorem OMA.solution : type_of% @OMA.S_mo_456764.main := by
  intro k hk1 hk2 a
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · obtain ⟨m, hm⟩ := dvd_12_sq_mul_sq_sub_one a
    refine ⟨m, ?_⟩
    have hm_q : (a : ℚ) ^ 2 * ((a : ℚ) ^ 2 - 1) = 12 * (m : ℚ) := by exact_mod_cast hm
    norm_num
    linear_combination hm_q / 12
  · obtain ⟨m, hm⟩ := dvd_120_cube_mul_pow4_sub_one a
    refine ⟨-m, ?_⟩
    have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
    have hsum5 := sum_bernoulli 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      bernoulli_zero, bernoulli_one, bernoulli_two, hb3] at hsum5
    have hb4 : bernoulli 4 = -1 / 30 := by
      have hc52 : Nat.choose 5 2 = 10 := by decide
      rw [hc52] at hsum5
      norm_num at hsum5
      linarith
    have hm_q : (a : ℚ) ^ 3 * ((a : ℚ) ^ 4 - 1) = 120 * (m : ℚ) := by exact_mod_cast hm
    norm_num
    rw [hb4]
    push_cast
    linear_combination -hm_q / 120
