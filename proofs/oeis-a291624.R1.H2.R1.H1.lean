import OMAReductions.R_oeis_a291624_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Step oeis-a291624.R1.H2.R1.H1: for each 300 < n ≤ 400 not divisible by 4, explicit x, y, z, w
-- with n = x^2+y^2+z^2+w^2 and p - 2, p, p + 4 prime for p = x + 2y + 5z (norm_num); 4 ∣ n cases by omega.

theorem OMA.solution : OMA.R_oeis_a291624_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a291624_R1_H2_R1.H1
  intro n h1 h2 _ h4
  interval_cases n
  · refine ⟨16, 6, 3, 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨0, 2, 3, 17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, 1, 3, 17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨7, 0, 0, 16, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨0, 4, 1, 17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, 9, 0, 15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨8, 0, 7, 14, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15, 9, 2, 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15, 9, 2, 1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨13, 0, 0, 12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12, 13, 1, 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 1, 0, 17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨9, 2, 6, 14, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1, 0, 14, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15, 9, 2, 3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨8, 0, 1, 16, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 3, 0, 12, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 5, 0, 17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1, 16, 2, 8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨0, 1, 1, 18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6, 1, 1, 17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2, 0, 1, 18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 4, 0, 17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨0, 9, 5, 15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨11, 4, 0, 14, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, 3, 0, 18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15, 9, 2, 5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3, 0, 2, 18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 0, 0, 17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨0, 7, 1, 17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨0, 4, 1, 18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12, 1, 1, 14, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 1, 2, 17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2, 18, 1, 4, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16, 1, 5, 8, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 1, 0, 15, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨18, 0, 5, 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18, 0, 5, 1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, 3, 7, 17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨18, 0, 5, 2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, 0, 1, 17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, 1, 8, 17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨17, 8, 2, 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 5, 18, 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18, 5, 3, 1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨19, 0, 0, 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨0, 19, 1, 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨0, 1, 1, 19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨19, 0, 0, 2, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, 0, 1, 19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1, 1, 2, 19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨7, 8, 16, 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 0, 0, 3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨0, 19, 1, 3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨7, 18, 0, 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨0, 7, 1, 18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, 3, 1, 19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨0, 4, 19, 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨0, 4, 19, 1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨0, 9, 17, 3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨4, 2, 19, 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3, 18, 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 3, 18, 1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨4, 12, 15, 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 0, 0, 5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 19, 0, 1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨8, 0, 1, 18, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 1, 0, 10, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 13, 2, 13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨14, 0, 1, 14, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 15, 0, 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 15, 0, 1, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨19, 0, 0, 6, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6, 1, 19, 0, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6, 1, 1, 19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · omega
