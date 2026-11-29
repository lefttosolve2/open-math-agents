import OMAReductions.R_oeis_a069804_R1
import Mathlib

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a069804_R1.H1 := by
  intro q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by rfl, 2, by norm_num, by rfl, by norm_num, by norm_num, ?_⟩
    intro r h1 h2
    interval_cases r <;> norm_num
  · refine ⟨by rfl, 3, by norm_num, by rfl, by norm_num, by norm_num, ?_⟩
    intro r h1 h2
    interval_cases r <;> norm_num
  · refine ⟨by rfl, 5, by norm_num, by rfl, by norm_num, by norm_num, ?_⟩
    intro r h1 h2
    interval_cases r <;> norm_num
  · refine ⟨by rfl, 7, by norm_num, by rfl, by norm_num, by norm_num, ?_⟩
    intro r h1 h2
    interval_cases r <;> norm_num
  · refine ⟨by rfl, 181, by norm_num, by rfl, by norm_num, by norm_num, ?_⟩
    intro r h1 h2
    interval_cases r <;> norm_num
  · refine ⟨by rfl, 787, by norm_num, by rfl, by norm_num, by norm_num, ?_⟩
    intro r h1 h2
    interval_cases r <;> norm_num
  · refine ⟨by rfl, 919, by norm_num, by rfl, by norm_num, by norm_num, ?_⟩
    intro r h1 h2
    interval_cases r <;> norm_num
