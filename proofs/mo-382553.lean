import OMAStatements.S_mo_382553
import Mathlib

private lemma nearest {r : ℝ} {z : ℂ} (hz : z ∈ Metric.sphere 0 r) :
    ∀ u ∈ Metric.sphere (0 : ℂ) r, dist (0 : ℂ) z ≤ dist 0 u := by
  intro u hu
  rw [dist_comm 0 z, dist_comm 0 u, Metric.mem_sphere.mp hz, Metric.mem_sphere.mp hu]

theorem OMA.solution : type_of% @OMA.S_mo_382553.main := by
  intro r hr
  have hz : (r : ℂ) ∈ Metric.sphere 0 r := by simp [Metric.mem_sphere, abs_of_pos hr]
  have hw : -(r : ℂ) ∈ Metric.sphere 0 r := by simp [Metric.mem_sphere, abs_of_pos hr]
  refine ⟨Metric.mem_ball_self hr, r, -(r : ℂ), ?_, hz, hw, nearest hz, nearest hw⟩
  intro h
  have e := congrArg Complex.re h
  simp at e
  linarith
