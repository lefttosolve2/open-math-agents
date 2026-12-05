import OMAStatements.S_mo_201374
import Mathlib

/-!
This is exactly Thales' theorem as stated in Mathlib
(EuclideanGeometry.Sphere.angle_eq_pi_div_two_iff_mem_sphere_of_isDiameter).
-/

theorem OMA.solution : type_of% @OMA.S_mo_201374.main := by
  intro s a b c hd
  exact EuclideanGeometry.Sphere.angle_eq_pi_div_two_iff_mem_sphere_of_isDiameter hd
