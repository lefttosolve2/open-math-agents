import OMAStatements.S_mo_475982
import Mathlib

/-!
Shorter proof of the metric-ball criterion previously formalized by @marcusbuffett.
The annulus margin directly bounds the diameter since the positive-radius ball is nonempty.
-/

open OMA.S_mo_475982

theorem OMA.solution : type_of% @OMA.S_mo_475982.main := by
  intro X _ x r hr
  constructor
  · intro h
    refine ⟨(2 * r - Metric.diam (Metric.ball x r)) / 4, by linarith, ?_⟩
    intro y z hy hyr hz hzr
    have hd := Metric.dist_le_diam_of_mem Metric.isBounded_ball
      (Metric.mem_ball'.mpr hyr) (Metric.mem_ball'.mpr hzr)
    unfold gromovProduct
    linarith
  · rintro ⟨ε, hε, hannulus⟩
    have hd : Metric.diam (Metric.ball x r) ≤ 2 * r - ε := by
      apply Metric.diam_le_of_forall_dist_le_of_nonempty (Metric.nonempty_ball.mpr hr)
      intro y hy z hz
      rw [Metric.mem_ball'] at hy hz
      by_cases h : r - ε < dist x y ∧ r - ε < dist x z
      · have hg := hannulus y z h.1 hy h.2 hz
        unfold gromovProduct at hg
        linarith
      · have ht := dist_triangle_left y z x
        simp only [not_and_or, not_lt] at h
        rcases h with h | h <;> linarith
    linarith
