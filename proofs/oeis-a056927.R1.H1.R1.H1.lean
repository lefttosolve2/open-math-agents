import OMAReductions.R_oeis_a056927_R1_H1_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Step oeis-a056927.R1.H1.R1.H1: an explicit prime between m^2 and (m+1)^2 for each even
-- 64 ≤ m ≤ 213 (norm_num).

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a056927_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a056927_R1_H1_R1.H1
  intro m h1 h2 he
  interval_cases m <;> try exact absurd he (by decide)
  · refine ⟨4099, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4357, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4637, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4903, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5189, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5477, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5779, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6089, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6421, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6733, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7057, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7411, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7753, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8101, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8467, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8837, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨9221, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨9613, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10007, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10427, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10831, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11239, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11677, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12101, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12547, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13001, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13457, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13931, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14401, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14887, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15377, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15877, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16411, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16901, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17431, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17957, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18503, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19051, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19603, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20173, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20743, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨21317, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨21911, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨22501, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23117, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23719, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨24337, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨24967, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25601, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨26249, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨26903, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨27581, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨28229, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨28901, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29587, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨30293, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨30977, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨31687, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨32401, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨33149, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨33857, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨34603, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨35353, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨36107, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨36871, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37643, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨38431, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨39209, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨40009, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨40813, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨41617, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨42437, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43271, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨44101, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨44953, ?_, ?_, ?_⟩ <;> norm_num
