import OMAStatements.S_mo_368498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368498.main := by
  refine ⟨by decide, ?_⟩
  intro h
  have := h 3 ![3, 4, 5] ![0, 1, 2] (by decide) (by decide)
  rw [Matrix.det_fin_three] at this
  simp [Matrix.submatrix, OMA.S_mo_368498.inc, OMA.S_mo_368498.edges] at this
  obtain ⟨s, hs⟩ := this
  cases s <;> simp at hs
