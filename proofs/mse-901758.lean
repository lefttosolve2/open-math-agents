import OMAStatements.S_mse_901758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_901758.main := by
  intro x y z
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hsum : x ^ 2012 * (x - 1) ^ 2 + y ^ 2012 * (y - 1) ^ 2 + z ^ 2012 * (z - 1) ^ 2 = 0 := by
      linear_combination h3 - 2 * h2 + h1
    have px : 0 ≤ x ^ 2012 * (x - 1) ^ 2 :=
      mul_nonneg (by rw [show x ^ 2012 = (x ^ 1006) ^ 2 by ring]; exact sq_nonneg _) (sq_nonneg _)
    have py : 0 ≤ y ^ 2012 * (y - 1) ^ 2 :=
      mul_nonneg (by rw [show y ^ 2012 = (y ^ 1006) ^ 2 by ring]; exact sq_nonneg _) (sq_nonneg _)
    have pz : 0 ≤ z ^ 2012 * (z - 1) ^ 2 :=
      mul_nonneg (by rw [show z ^ 2012 = (z ^ 1006) ^ 2 by ring]; exact sq_nonneg _) (sq_nonneg _)
    have two : ∀ t : ℝ, t ^ 2012 * (t - 1) ^ 2 = 0 → t = 0 ∨ t = 1 := by
      intro t ht
      rcases mul_eq_zero.mp ht with h | h
      · left
        exact (pow_eq_zero_iff (by norm_num)).mp h
      · right
        have := (pow_eq_zero_iff (by norm_num)).mp h
        linarith
    have cx := two x (by linarith)
    have cy := two y (by linarith)
    have cz := two z (by linarith)
    rcases cx with rfl | rfl <;> rcases cy with rfl | rfl <;> rcases cz with rfl | rfl <;>
      norm_num at h1 <;> norm_num
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num
