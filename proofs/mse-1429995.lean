import OMAStatements.S_mse_1429995
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1429995.main := by
  intro x1 y1 x2 y2 hz
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hirr : Irrational (Real.sqrt 5) := by simpa using Nat.prime_five.irrational_sqrt
  have hd : (x2 : ℝ) ^ 2 - 5 * (y2 : ℝ) ^ 2 ≠ 0 := by
    intro hd
    have h1 : ((x2 : ℝ) + y2 * Real.sqrt 5) * ((x2 : ℝ) - y2 * Real.sqrt 5) = 0 := by
      linear_combination hd - (y2 : ℝ) ^ 2 * hs
    have h2 : (x2 : ℝ) - y2 * Real.sqrt 5 = 0 := (mul_eq_zero.mp h1).resolve_left hz
    by_cases hy : y2 = 0
    · apply hz
      rw [hy] at h2 ⊢
      simp only [Rat.cast_zero] at h2 ⊢
      linarith
    · have hy' : (y2 : ℝ) ≠ 0 := by exact_mod_cast hy
      apply hirr
      refine Set.mem_range.mpr ⟨x2 / y2, ?_⟩
      push_cast
      rw [div_eq_iff hy']
      linarith
  refine ⟨(x1 * x2 - 5 * y1 * y2) / (x2 ^ 2 - 5 * y2 ^ 2), (y1 * x2 - x1 * y2) / (x2 ^ 2 - 5 * y2 ^ 2), ?_⟩
  rw [div_eq_iff hz]
  push_cast
  have key : (((x1 : ℝ) * x2 - 5 * y1 * y2) + ((y1 : ℝ) * x2 - x1 * y2) * Real.sqrt 5)
      * ((x2 : ℝ) + y2 * Real.sqrt 5) = ((x1 : ℝ) + y1 * Real.sqrt 5) * ((x2 : ℝ) ^ 2 - 5 * (y2 : ℝ) ^ 2) := by
    linear_combination (((y1 : ℝ) * x2 - x1 * y2) * y2) * hs
  calc (x1 : ℝ) + y1 * Real.sqrt 5
      = ((x1 : ℝ) + y1 * Real.sqrt 5) * ((x2 : ℝ) ^ 2 - 5 * (y2 : ℝ) ^ 2)
        / ((x2 : ℝ) ^ 2 - 5 * (y2 : ℝ) ^ 2) := (mul_div_cancel_right₀ _ hd).symm
    _ = (((x1 : ℝ) * x2 - 5 * y1 * y2) + ((y1 : ℝ) * x2 - x1 * y2) * Real.sqrt 5)
        * ((x2 : ℝ) + y2 * Real.sqrt 5) / ((x2 : ℝ) ^ 2 - 5 * (y2 : ℝ) ^ 2) := by rw [key]
    _ = (((x1 : ℝ) * x2 - 5 * y1 * y2) / ((x2 : ℝ) ^ 2 - 5 * (y2 : ℝ) ^ 2)
        + ((y1 : ℝ) * x2 - x1 * y2) / ((x2 : ℝ) ^ 2 - 5 * (y2 : ℝ) ^ 2) * Real.sqrt 5)
        * ((x2 : ℝ) + y2 * Real.sqrt 5) := by ring
