import OMAStatements.S_mse_2246736
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2246736.main := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  set s := Real.sqrt 2 with hsdef
  have hval : 2 * s + 3 * (3 * s / 2) + 5 * (5 * s / 2) = 19 * s := by ring
  refine ⟨by linear_combination (19 / 2) * hs2, ?_, ?_⟩
  · intro x y z h
    rw [hval]
    have hV : (2 * x + 3 * y + 5 * z) ^ 2 ≤ 722 := by
      nlinarith [sq_nonneg (2 * y - 3 * x), sq_nonneg (2 * z - 5 * x), sq_nonneg (3 * z - 5 * y)]
    have fin : ∀ V : ℝ, V ^ 2 ≤ 722 → V ≤ 19 * s := by
      intro V hV
      nlinarith [mul_pos hs hs]
    exact fin _ hV
  · intro x y z h hV
    rw [hval] at hV
    have hV2 : (2 * x + 3 * y + 5 * z) ^ 2 = 722 := by
      rw [hV]
      linear_combination 361 * hs2
    have hsum : (2 * y - 3 * x) ^ 2 + (2 * z - 5 * x) ^ 2 + (3 * z - 5 * y) ^ 2 = 0 := by
      linear_combination 38 * h - hV2
    have q1 : (2 * y - 3 * x) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * y - 3 * x), sq_nonneg (2 * z - 5 * x), sq_nonneg (3 * z - 5 * y)]
    have q2 : (2 * z - 5 * x) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * y - 3 * x), sq_nonneg (2 * z - 5 * x), sq_nonneg (3 * z - 5 * y)]
    have e1 := (pow_eq_zero_iff two_ne_zero).mp q1
    have e2 := (pow_eq_zero_iff two_ne_zero).mp q2
    refine ⟨by linarith, by linarith, by linarith⟩
