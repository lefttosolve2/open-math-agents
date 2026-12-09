import OMAReductions.R_oeis_a071636_R1_H1_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

theorem OMA.solution : OMA.R_oeis_a071636_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a071636_R1_H1_R1_H2_R1.H1
  intro n h1 h2 hm
  interval_cases n <;> try omega
  · refine ⟨5, 317, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, 317, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨53, 317, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 389, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29, 389, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨53, 389, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
