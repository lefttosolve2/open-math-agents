import OMAStatements.S_mse_3842882
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3842882.main := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi]
  have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs4 : 4 < Real.sqrt 17 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5 : Real.sqrt 17 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [abs_of_nonneg (sq_nonneg x), gt_iff_lt, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases ha : x < (-3 - Real.sqrt 17) / 2
    · exact Or.inl (Or.inl ha)
    · push_neg at ha
      have hr : (-3 + Real.sqrt 17) / 2 < x := by nlinarith
      by_cases hb : x < 1
      · exact Or.inl (Or.inr ⟨hr, hb⟩)
      · push_neg at hb
        right
        nlinarith
  · rintro ((h | ⟨h1, h2⟩) | h)
    · constructor
      · nlinarith [mul_pos (by linarith : (0:ℝ) < (-3 - Real.sqrt 17) / 2 - x) (by linarith : (0:ℝ) < (-3 + Real.sqrt 17) / 2 - x)]
      · nlinarith [sq_nonneg x]
    · constructor
      · nlinarith [mul_pos (by linarith : (0:ℝ) < x - (-3 + Real.sqrt 17) / 2) (by linarith : (0:ℝ) < x - (-3 - Real.sqrt 17) / 2)]
      · nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - x) (by linarith : (0:ℝ) < 2 - x)]
    · constructor
      · nlinarith [sq_nonneg x]
      · nlinarith [mul_pos (by linarith : (0:ℝ) < x - 1) (by linarith : (0:ℝ) < x - 2)]
