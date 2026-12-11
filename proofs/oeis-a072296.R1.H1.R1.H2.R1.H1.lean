import OMAReductions.R_oeis_a072296_R1_H1_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Step oeis-a072296.R1.H1.R1.H2.R1.H1: each 60 < m <= 210 with m % 6 = 2 or 4 as a sum of two primes (norm_num).

theorem OMA.solution : OMA.R_oeis_a072296_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a072296_R1_H1_R1_H2_R1.H1
  intro m h1 h2 hm
  interval_cases m
  · omega
  · refine ⟨3, 59, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3, 61, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨7, 61, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3, 67, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨3, 71, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3, 73, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨7, 73, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3, 79, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨3, 83, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨5, 83, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨3, 89, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨5, 89, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨19, 79, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3, 97, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨3, 101, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3, 103, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨3, 107, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3, 109, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨3, 113, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨5, 113, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨13, 109, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨11, 113, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨19, 109, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3, 127, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨3, 131, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨5, 131, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨3, 137, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3, 139, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨7, 139, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨11, 137, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨3, 149, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3, 151, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨7, 151, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3, 157, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨7, 157, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3, 163, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨3, 167, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨5, 167, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨3, 173, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨5, 173, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨3, 179, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3, 181, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨7, 181, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨11, 179, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨3, 191, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3, 193, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨3, 197, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3, 199, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
  · omega
  · refine ⟨7, 199, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨11, 197, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · omega
