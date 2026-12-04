import OMAStatements.S_mo_304145
import Mathlib

open MeasureTheory OMA.S_mo_304145

private lemma frac_zero (c s x : ℝ) : fracConst c s x = 0 := by
  simp [fracConst, show 2*c-c-c = 0 by ring]

theorem OMA.solution : type_of% @OMA.S_mo_304145.main := by
  intro s _ _
  simp [frac_zero, memLp_const_iff]
