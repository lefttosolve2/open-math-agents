import OMAStatements.S_mo_368498
import Mathlib

open OMA.S_mo_368498

theorem OMA.solution : type_of% @OMA.S_mo_368498.main := by
  refine ⟨by decide, ?_⟩
  intro htu
  have hdet := htu 3 ![3, 4, 5] ![0, 1, 2] (by decide) (by decide)
  have hval : (inc.submatrix ![3, 4, 5] ![0, 1, 2]).det = -2 := by
    rw [Matrix.det_fin_three]
    decide
  rw [hval] at hdet
  rcases hdet with ⟨s, hs⟩
  cases s <;> simp at hs
