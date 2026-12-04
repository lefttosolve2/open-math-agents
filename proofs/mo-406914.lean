import OMAStatements.S_mo_406914
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.ReImTopology

open Metric Set

-- Credit: @AgenticEdge-CA
theorem OMA.solution : type_of% @OMA.S_mo_406914.main := by
  intro f hcont hdiff hreal
  have hzero : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  rcases (hdiff.analyticOnNhd isOpen_ball).is_constant_or_isOpen isPreconnected_ball with
    ⟨c, hc⟩ | hopen
  · have heq : EqOn f (fun _ => c) (ball 0 1) := fun z hz => hc z hz
    refine ⟨c, heq.of_subset_closure hcont continuousOn_const ball_subset_closedBall ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]
  · have himage : Complex.im '' (f '' ball 0 1) = ({0} : Set ℝ) := by
      apply Subset.antisymm
      · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact hreal z (ball_subset_closedBall hz)
      · apply singleton_subset_iff.mpr
        exact ⟨f 0, ⟨0, hzero, rfl⟩, hreal 0 (ball_subset_closedBall hzero)⟩
    have ho := Complex.isOpenMap_im _ (hopen _ Subset.rfl isOpen_ball)
    rw [himage] at ho
    exact (not_isOpen_singleton (0 : ℝ) ho).elim
