import OMAStatements.S_mo_204275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_204275.main := by
  intro s t
  have hD : (1 + s ^ 2 + t ^ 2) ≠ 0 := by positivity
  have h1w : 1 + OMA.S_mo_204275.w s t = 2 / (1 + s ^ 2 + t ^ 2) := by
    simp only [OMA.S_mo_204275.w]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [OMA.S_mo_204275.u, OMA.S_mo_204275.v, OMA.S_mo_204275.w]
    field_simp
    ring
  · rw [h1w]
    simp only [OMA.S_mo_204275.u]
    field_simp
  · rw [h1w]
    simp only [OMA.S_mo_204275.v]
    field_simp
