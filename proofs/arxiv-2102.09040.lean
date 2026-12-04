import OMAStatements.S_arxiv_2102_09040
import Mathlib

open OMA.S_arxiv_2102_09040 unitInterval

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_09040.main := by
  intro γ z hz h01
  have hl := (AddCircle.isCoveringMap_coe (2 * Real.pi : ℝ)).liftPath_lifts
    (direction γ z hz) (γ 0 - z).arg rfl
  have h1 : ((liftedAngle γ z hz 1 : ℝ) : Real.Angle) = direction γ z hz 1 :=
    congrFun hl 1
  have h0 : ((liftedAngle γ z hz 0 : ℝ) : Real.Angle) = direction γ z hz 0 :=
    congrFun hl 0
  have hd : direction γ z hz 1 = direction γ z hz 0 := by
    show (((γ 1 - z).arg : ℝ) : Real.Angle) = (((γ 0 - z).arg : ℝ) : Real.Angle)
    rw [h01]
  have : ((liftedAngle γ z hz 1 : ℝ) : Real.Angle) = ((liftedAngle γ z hz 0 : ℝ) : Real.Angle) := by
    rw [h1, h0, hd]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp this
  exact ⟨k, hk⟩
