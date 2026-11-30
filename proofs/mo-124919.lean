import OMAStatements.S_mo_124919
import Mathlib

open EuclideanGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_124919.main := by
  intro V _ _ _ A B C h
  have h1 : ¬ Collinear ℝ ({C, A, B} : Set V) := by
    rwa [show ({C, A, B} : Set V) = {A, B, C} by grind]
  have h2 : ¬ Collinear ℝ ({B, A, C} : Set V) := by
    rwa [show ({B, A, C} : Set V) = {A, B, C} by grind]
  have h3 : ¬ Collinear ℝ ({C, B, A} : Set V) := by
    rwa [show ({C, B, A} : Set V) = {A, B, C} by grind]
  have h4 : ¬ Collinear ℝ ({B, C, A} : Set V) := by
    rwa [show ({B, C, A} : Set V) = {A, B, C} by grind]
  have e1 := angle_le_iff_dist_le h1
  have e2 := angle_le_iff_dist_le h2
  have e3 := angle_le_iff_dist_le h3
  have e4 := angle_le_iff_dist_le h4
  rw [angle_comm C B A, angle_comm C A B] at e1
  rw [angle_comm B C A] at e2
  rw [angle_comm C A B, angle_comm C B A] at e3
  rw [angle_comm B C A] at e4
  refine ⟨fun ⟨k1, k2⟩ => ⟨?_, ?_⟩, fun ⟨k1, k2⟩ => ⟨?_, ?_⟩⟩
  · have := e1.mp k1; rw [dist_comm C A, dist_comm C B] at this; exact this
  · have := e2.mp k2; rw [dist_comm B A] at this; exact this
  · have := e3.mp k1; rw [dist_comm C B, dist_comm C A] at this; exact this
  · have := e4.mp k2; rw [dist_comm B A] at this; exact this
