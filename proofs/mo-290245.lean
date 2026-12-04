import OMAStatements.S_mo_290245
import Mathlib

open OMA.S_mo_290245

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290245.main) := by
  intro h
  have hl : line 0 1 0 1 = fun _ => (1 : ℝ) := by
    funext x; simp [line]
  have := h 0 1 0 0 0 1 0 1 (by norm_num) (by norm_num) 1 (by rw [hl]; norm_num)
  rw [hl] at this
  simp at this
