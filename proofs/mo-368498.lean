import OMAStatements.S_mo_368498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_368498.main := by
  refine ⟨by decide, ?_⟩
  intro h
  have := h 3 ![3, 4, 5] id (by decide) (by decide)
  obtain ⟨s, hs⟩ := this
  have hd : (OMA.S_mo_368498.inc.submatrix ![3, 4, 5] id).det = -2 := by
    rw [Matrix.det_fin_three]
    simp [OMA.S_mo_368498.inc, OMA.S_mo_368498.edges]
  rw [hd] at hs
  cases s <;> simp at hs
