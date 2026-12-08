import OMAStatements.S_mse_23259
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_23259.main := by
  have key : ∀ u v : Fin 3 → ℝ, dotProduct (crossProduct u v) (crossProduct u v) = dotProduct u u * dotProduct v v - dotProduct u v ^ 2 := by
    intro u v
    first
      | (rw [cross_dot_cross, dotProduct_comm v u]
         ring)
      | (rw [cross_dot_cross]
         ring)
      | (simp [crossProduct, dotProduct, Fin.sum_univ_three]
         ring)
  refine ⟨key, fun u v hu hv => ?_⟩
  rw [key, hu, hv]
  constructor
  · intro h
    have h2 : dotProduct u v ^ 2 = 0 := by linarith
    exact (pow_eq_zero_iff two_ne_zero).mp h2
  · intro h
    rw [h]
    ring
