import OMAStatements.S_mo_384084
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384084.main := by
  intro d ι F s hcard hconv hinter
  apply Convex.helly_theorem (𝕜 := ℝ) (by rwa [finrank_euclideanSpace_fin]) hconv
  intro I hI hIcard
  exact hinter I hI (by rwa [finrank_euclideanSpace_fin] at hIcard)
