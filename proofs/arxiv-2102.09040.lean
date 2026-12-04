import OMAStatements.S_arxiv_2102_09040
import Mathlib

/-!
The lifted angle projects to the direction at every time, and starts at the argument of
γ 0 - z. Since γ 0 = γ 1, its values at 0 and 1 have the same image in Real.Angle, so they
differ by an integer multiple of 2π.
-/

open OMA.S_arxiv_2102_09040 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_09040.main := by
  intro γ z hz h01
  have hl := congrFun ((AddCircle.isCoveringMap_coe (2 * Real.pi)).liftPath_lifts
    (direction γ z hz) (γ 0 - z).arg rfl) 1
  have h0 : liftedAngle γ z hz 0 = (γ 0 - z).arg :=
    (AddCircle.isCoveringMap_coe (2 * Real.pi)).liftPath_zero (direction γ z hz) (γ 0 - z).arg rfl
  have e1 : ((liftedAngle γ z hz 1 : ℝ) : Real.Angle) = ((liftedAngle γ z hz 0 : ℝ) : Real.Angle) := by
    rw [h0, h01]
    exact hl
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp e1
  exact ⟨k, hk⟩
