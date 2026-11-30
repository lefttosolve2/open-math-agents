import OMAStatements.S_mo_368498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368498.main := by
  refine ⟨by decide, ?_⟩
  intro h
  have h3 := h 3 ![3, 4, 5] ![0, 1, 2] (by decide) (by decide)
  have hdet : (OMA.S_mo_368498.inc.submatrix ![(3 : Fin 6), 4, 5] ![(0 : Fin 3), 1, 2]).det = -2 := by
    rw [Matrix.det_fin_three]
    decide
  rw [hdet] at h3
  obtain ⟨s, hs⟩ := h3
  cases s <;> simp at hs
