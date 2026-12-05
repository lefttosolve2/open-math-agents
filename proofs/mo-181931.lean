import OMAStatements.S_mo_181931
import Mathlib

open CategoryTheory CategoryTheory.Limits Polynomial Matrix MvPolynomial
open scoped BigOperators TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_181931.main := by
  intro K P _ _ rank det degree line hr hd v target hdeg
  let v' : K := v + line target - line (det v)
  refine ⟨v', ?_, ?_, ?_⟩
  · simp [v', map_add, map_sub, hr]
  · simp [v', map_add, map_sub, hd]
  · have hdet : det v' = target := by
      simp [v', map_add, map_sub, hd]
    rw [hdet]
    exact hdeg
