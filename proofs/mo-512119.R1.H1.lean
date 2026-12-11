import OMAReductions.R_mo_512119_R1
import Mathlib

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_mo_512119_R1.H1 := by
  intro M hM hN
  interval_cases M
  · refine ⟨![1], by decide, ⟨⟨0, by norm_num⟩, by decide⟩, ?_⟩
    intro x h1 h2
    interval_cases x <;> norm_num [Fin.sum_univ_succ]
  · refine ⟨![0, 1], by decide, ⟨⟨1, by norm_num⟩, by decide⟩, ?_⟩
    intro x h1 h2
    interval_cases x <;> norm_num [Fin.sum_univ_succ]
  · refine ⟨![1, 1, 0], by decide, ⟨⟨0, by norm_num⟩, by decide⟩, ?_⟩
    intro x h1 h2
    interval_cases x <;> norm_num [Fin.sum_univ_succ]
  · refine ⟨![2, 1, 1, 0], by decide, ⟨⟨0, by norm_num⟩, by decide⟩, ?_⟩
    intro x h1 h2
    interval_cases x <;> norm_num [Fin.sum_univ_succ]
  · refine ⟨![0, 5, 0, 1, 0], by decide, ⟨⟨1, by norm_num⟩, by decide⟩, ?_⟩
    intro x h1 h2
    interval_cases x <;> norm_num [Fin.sum_univ_succ]
  · refine ⟨![4, 0, 0, 0, 0, 2], by decide, ⟨⟨0, by norm_num⟩, by decide⟩, ?_⟩
    intro x h1 h2
    interval_cases x <;> norm_num [Fin.sum_univ_succ]
  · refine ⟨![5, 5, 0, 0, 0, 0, 0], by decide, ⟨⟨0, by norm_num⟩, by decide⟩, ?_⟩
    intro x h1 h2
    interval_cases x <;> norm_num [Fin.sum_univ_succ]
  · refine ⟨![7, 4, 0, 1, 0, 0, 0, 0], by decide, ⟨⟨0, by norm_num⟩, by decide⟩, ?_⟩
    intro x h1 h2
    interval_cases x <;> norm_num [Fin.sum_univ_succ]
  · refine ⟨![0, 0, 0, 0, 8, 6, 0, 2, 0], by decide, ⟨⟨4, by norm_num⟩, by decide⟩, ?_⟩
    intro x h1 h2
    interval_cases x <;> norm_num [Fin.sum_univ_succ]
