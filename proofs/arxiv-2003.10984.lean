import OMAStatements.S_arxiv_2003_10984
import Mathlib

/-! Comparison of the numerical conditions.
Part 1: if `d * a ^ 2 = 6 * n ^ 2 + 6 * n + 2` then with `m = -3 * (n + 1) ^ 2` one has
`2 * m ^ 2 + 2 * m + 2 = (6 * n ^ 2 + 6 * n + 2) * (3 * (n + 1) ^ 2 + 3 * (n + 1) + 1)`.
Parts 2 and 3: `d = 42` (a multiple of 6 never satisfies the four point condition, by reduction mod 6).
Part 4: `d = 338 = 2 * 13 ^ 2` with `n = 7`; the two point condition would give
`(26 * a) ^ 2 = (2 * n + 1) ^ 2 + 3`, impossible for `a ≠ 0`. -/

open OMA.S_arxiv_2003_10984 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10984.main := by
  have adm42 : admissible 42 := by norm_num [admissible]
  have nf : ∀ d : ℤ, d % 6 = 0 → ¬ fourPointCondition d := by
    rintro d hd ⟨n, a, -, h⟩
    obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hd
    have h' : 6 * (k * a ^ 2) = 6 * n ^ 2 + 6 * n + 2 := by linear_combination h
    omega
  have nt : ¬ twoPointCondition 338 := by
    rintro ⟨n, a, ha, h⟩
    have hX : (26 : ℤ) ≤ |26 * a| := by
      have h1 : (1 : ℤ) ≤ |a| := Int.one_le_abs ha
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 26)]
      linarith
    have hY : (0 : ℤ) ≤ |2 * n + 1| := abs_nonneg _
    have e : |26 * a| ^ 2 = |2 * n + 1| ^ 2 + 3 := by
      rw [sq_abs, sq_abs]
      linear_combination 2 * h
    generalize |26 * a| = X at hX e
    generalize |2 * n + 1| = Y at hY e
    have hlt : Y + 1 ≤ X := by
      by_contra hc
      have hc' : X ≤ Y := by omega
      nlinarith [mul_self_le_mul_self (by linarith : (0 : ℤ) ≤ X) hc']
    have hY1 : Y ≤ 1 := by
      nlinarith [mul_self_le_mul_self (by linarith : (0 : ℤ) ≤ Y + 1) hlt]
    nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℤ) ≤ 26) hX, mul_self_le_mul_self hY hY1]
  refine ⟨?_, ⟨42, adm42, ⟨4, by norm_num⟩, nf 42 (by norm_num)⟩,
    ⟨42, adm42, ⟨4, 1, by norm_num, by norm_num⟩, nf 42 (by norm_num)⟩,
    ⟨338, by norm_num [admissible], ⟨7, 1, by norm_num, by norm_num⟩, nt⟩⟩
  rintro d - ⟨n, a, -, h⟩
  exact ⟨-3 * (n + 1) ^ 2, Dvd.intro (a ^ 2 * (3 * (n + 1) ^ 2 + 3 * (n + 1) + 1))
    (by linear_combination (3 * (n + 1) ^ 2 + 3 * (n + 1) + 1) * h)⟩
