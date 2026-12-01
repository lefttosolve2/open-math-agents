import OMAStatements.S_mo_47076
import Mathlib

open OMA.S_mo_47076

theorem OMA.solution : type_of% @OMA.S_mo_47076.main := by
  intro H S u a b h1 h2 h3
  obtain ⟨hS1, hS2⟩ := abs_le.mp h1
  obtain ⟨hu1, hu2⟩ := abs_le.mp h2
  obtain ⟨h31, h32⟩ := abs_le.mp h3
  have p1 : 0 ≤ (H - S) * (a + b) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have p2 : 0 ≤ (H - S) * (a - b) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have p3 : 0 ≤ (H + S) * (a + b) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have p4 : 0 ≤ (H + S) * (a - b) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  rcases le_total 0 (S * a * b) with hq | hq
  · right
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + u) hq]
  · left
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - u) (neg_nonneg.2 hq)]
