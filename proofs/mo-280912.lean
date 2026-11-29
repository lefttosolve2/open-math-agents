import OMAStatements.S_mo_280912
import Mathlib

open OMA.S_mo_280912 in
theorem OMA.solution : type_of% @OMA.S_mo_280912.main := by
  have hp : ∀ x y, p x y = 1 / 4 := fun _ _ => rfl
  have hq0 : ∀ y, q 0 y = 1 / 8 := fun _ => by simp [q]
  have hq1 : ∀ y, q 1 y = 3 / 8 := fun _ => by simp [q]
  have hpm : ∀ x, pm x = 1 / 2 := by
    intro x
    norm_num [pm, hp, Fin.sum_univ_two]
  have hqm0 : qm 0 = 1 / 4 := by norm_num [qm, hq0, Fin.sum_univ_two]
  have hqm1 : qm 1 = 3 / 4 := by norm_num [qm, hq1, Fin.sum_univ_two]
  refine ⟨fun x y => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hp]
    norm_num
  · unfold q
    split_ifs <;> norm_num
  · simp only [Fin.sum_univ_two, hp]
    norm_num
  · simp only [Fin.sum_univ_two, hq0, hq1]
    norm_num
  · simp only [Fin.sum_univ_two, hp, hpm, hq0, hq1, hqm0, hqm1]
    norm_num
  · simp only [Fin.sum_univ_two, hp, hq0, hq1]
    rw [show (1 / 4 : ℝ) - 1 / 8 = 1 / 8 by norm_num, show (1 / 4 : ℝ) - 3 / 8 = -(1 / 8) by norm_num,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    norm_num
