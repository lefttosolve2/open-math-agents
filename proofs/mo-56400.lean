import OMAStatements.S_mo_56400
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_56400.main := by
  intro C hC
  refine ⟨C + 1, by linarith, by simp, ?_⟩
  have hL : 0 < C + 1 := by linarith
  have hs : 0 < Real.sqrt (C + 1) := Real.sqrt_pos.mpr hL
  have : C / (C + 1) < 1 := by rw [div_lt_one hL]; linarith
  nlinarith
