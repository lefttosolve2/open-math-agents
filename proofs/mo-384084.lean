import OMAStatements.S_mo_384084
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384084.main := by
  intro d ι F s hs hconv hint
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  exact Convex.helly_theorem (𝕜 := ℝ) (by rw [hd]; exact hs) hconv (by rw [hd]; exact hint)
