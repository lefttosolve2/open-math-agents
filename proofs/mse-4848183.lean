import OMAStatements.S_mse_4848183
import Mathlib

open OMA.S_mse_4848183

theorem OMA.solution : type_of% @OMA.S_mse_4848183.main := by
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z
  · exact ⟨(0 : Fin 12), (0 : ℚ), by norm_num, by norm_num, by
        have he : ends (0 : Fin 12) = ((0, 0, 0), (0, 4, 0)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(2 : Fin 12), (0 : ℚ), by norm_num, by norm_num, by
        have he : ends (2 : Fin 12) = ((0, 0, 1), (0, 2, 1)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(10 : Fin 12), ((1 : ℚ) / 2), by norm_num, by norm_num, by
        have he : ends (10 : Fin 12) = ((0, 2, 2), (0, -2, 2)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(0 : Fin 12), ((1 : ℚ) / 4), by norm_num, by norm_num, by
        have he : ends (0 : Fin 12) = ((0, 0, 0), (0, 4, 0)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(2 : Fin 12), ((1 : ℚ) / 2), by norm_num, by norm_num, by
        have he : ends (2 : Fin 12) = ((0, 0, 1), (0, 2, 1)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(10 : Fin 12), ((1 : ℚ) / 4), by norm_num, by norm_num, by
        have he : ends (10 : Fin 12) = ((0, 2, 2), (0, -2, 2)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(0 : Fin 12), ((1 : ℚ) / 2), by norm_num, by norm_num, by
        have he : ends (0 : Fin 12) = ((0, 0, 0), (0, 4, 0)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(2 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by
        have he : ends (2 : Fin 12) = ((0, 0, 1), (0, 2, 1)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(10 : Fin 12), (0 : ℚ), by norm_num, by norm_num, by
        have he : ends (10 : Fin 12) = ((0, 2, 2), (0, -2, 2)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(6 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by
        have he : ends (6 : Fin 12) = ((1, 2, 0), (1, 0, 0)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(11 : Fin 12), ((1 : ℚ) / 2), by norm_num, by norm_num, by
        have he : ends (11 : Fin 12) = ((0, -2, 2), (2, 2, 0)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(8 : Fin 12), (0 : ℚ), by norm_num, by norm_num, by
        have he : ends (8 : Fin 12) = ((1, 0, 2), (1, 2, 2)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(6 : Fin 12), ((1 : ℚ) / 2), by norm_num, by norm_num, by
        have he : ends (6 : Fin 12) = ((1, 2, 0), (1, 0, 0)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(3 : Fin 12), ((1 : ℚ) / 2), by norm_num, by norm_num, by
        have he : ends (3 : Fin 12) = ((0, 1, 1), (2, 1, 1)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(8 : Fin 12), ((1 : ℚ) / 2), by norm_num, by norm_num, by
        have he : ends (8 : Fin 12) = ((1, 0, 2), (1, 2, 2)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(6 : Fin 12), (0 : ℚ), by norm_num, by norm_num, by
        have he : ends (6 : Fin 12) = ((1, 2, 0), (1, 0, 0)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(1 : Fin 12), ((1 : ℚ) / 2), by norm_num, by norm_num, by
        have he : ends (1 : Fin 12) = ((0, 4, 0), (2, 0, 2)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(8 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by
        have he : ends (8 : Fin 12) = ((1, 0, 2), (1, 2, 2)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(9 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by
        have he : ends (9 : Fin 12) = ((1, 2, 2), (2, 0, 0)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(4 : Fin 12), (0 : ℚ), by norm_num, by norm_num, by
        have he : ends (4 : Fin 12) = ((2, 0, 1), (2, 2, 1)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(1 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by
        have he : ends (1 : Fin 12) = ((0, 4, 0), (2, 0, 2)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(5 : Fin 12), (0 : ℚ), by norm_num, by norm_num, by
        have he : ends (5 : Fin 12) = ((2, 1, 0), (2, 1, 2)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(3 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by
        have he : ends (3 : Fin 12) = ((0, 1, 1), (2, 1, 1)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(5 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by
        have he : ends (5 : Fin 12) = ((2, 1, 0), (2, 1, 2)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(11 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by
        have he : ends (11 : Fin 12) = ((0, -2, 2), (2, 2, 0)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(4 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by
        have he : ends (4 : Fin 12) = ((2, 0, 1), (2, 2, 1)) := by rfl
        norm_num [pointOn, he]⟩
  · exact ⟨(7 : Fin 12), (1 : ℚ), by norm_num, by norm_num, by
        have he : ends (7 : Fin 12) = ((1, 0, 0), (2, 2, 2)) := by rfl
        norm_num [pointOn, he]⟩
