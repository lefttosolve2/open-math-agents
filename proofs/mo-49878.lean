import OMAStatements.S_mo_49878
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_49878.main := by
  intro x h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  norm_num [Finset.sum_range_succ, Nat.choose] at h0 h1 h2 h3 h4 h5 h6 h7
  have x0 : x 0 = 1 := by linarith
  have x1 : x 1 = 1 / 2 := by linarith
  have x2 : x 2 = 1 / 3 := by linarith
  have x3 : x 3 = 1 / 3 := by linarith
  have x4 : x 4 = 8 / 15 := by linarith
  have x5 : x 5 = 4 / 3 := by linarith
  have x6 : x 6 = 512 / 105 := by linarith
  have x7 : x 7 = 368 / 15 := by linarith
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩
