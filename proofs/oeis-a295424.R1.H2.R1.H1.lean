import OMAReductions.R_oeis_a295424_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Step oeis-a295424.R1.H2.R1.H1: each even 600 < n <= 750 as p + q with p, q prime and p a member
-- of a twin-prime pair (p - 2 or p + 2 prime), all by norm_num.

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a295424_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a295424_R1_H2_R1.H1
  intro n h1 h2 he h4
  interval_cases n <;> try exact absurd he (by decide)
  · refine ⟨3, 599, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 601, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 601, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 601, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 607, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 607, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 607, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 613, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 613, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 617, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 619, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 619, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 619, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 617, ?_, ?_, ?_, 13, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 619, ?_, ?_, ?_, 13, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 619, ?_, ?_, ?_, 11, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 631, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 631, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 631, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨41, 599, ?_, ?_, ?_, 43, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 631, ?_, ?_, ?_, 13, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 641, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 643, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 643, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 647, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 647, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 647, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 653, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 653, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 653, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 659, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 661, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 661, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 661, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 659, ?_, ?_, ?_, 13, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 661, ?_, ?_, ?_, 13, ?_, ?_⟩ <;> norm_num
  · refine ⟨13, 661, ?_, ?_, ?_, 11, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 673, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 673, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 677, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 677, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 677, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 683, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 683, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 683, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 673, ?_, ?_, ?_, 17, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 691, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 691, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 691, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 683, ?_, ?_, ?_, 19, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 691, ?_, ?_, ?_, 13, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 701, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 701, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 701, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 691, ?_, ?_, ?_, 17, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 709, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 709, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 709, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 701, ?_, ?_, ?_, 19, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 709, ?_, ?_, ?_, 13, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 719, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 719, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 719, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 709, ?_, ?_, ?_, 17, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 727, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 727, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 727, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 733, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 733, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 733, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 739, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 739, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨3, 743, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 743, ?_, ?_, ?_, 3, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 743, ?_, ?_, ?_, 5, ?_, ?_⟩ <;> norm_num
