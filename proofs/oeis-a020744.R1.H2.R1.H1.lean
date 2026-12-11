import OMAReductions.R_oeis_a020744_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Step oeis-a020744.R1.H2.R1.H1: each odd 5 < m ≤ 155 as a sum of three primes (norm_num).

theorem OMA.solution : OMA.R_oeis_a020744_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a020744_R1_H2_R1.H1
  intro m h1 h2 ho
  interval_cases m
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 3, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 5, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 7, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 11, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 13, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 17, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 19, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 5, 23, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 29, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 5, 31, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 37, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 41, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 43, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 47, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 47, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 5, 47, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 53, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 53, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 5, 53, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 59, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 5, 61, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 67, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 67, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 71, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 73, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 73, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 5, 73, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 79, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 79, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 83, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 83, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 5, 83, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 89, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 89, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 5, 89, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 7, 89, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 97, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 97, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 101, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 103, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 103, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 107, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 109, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 109, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 113, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 113, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 5, 113, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 7, 113, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 13, 109, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 11, 113, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 13, 113, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 127, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 127, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 131, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 131, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 5, 131, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 137, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 139, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 3, 139, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 5, 139, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 7, 139, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨3, 11, 137, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 149, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · exact absurd ho (by decide)
  · refine ⟨2, 2, 151, ?_, ?_, ?_, ?_⟩ <;> norm_num
