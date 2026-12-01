import OMAStatements.S_mo_263299
import Mathlib

open OMA.S_mo_263299
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_263299.main := by
  refine ⟨TemperedDistribution.delta (2 : ℝ), ?_, ?_⟩
  · intro h
    let b2 : ContDiffBump (2 : ℝ) := default
    have hb : HasCompactSupport (fun x : ℝ => (b2 x : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        (ContDiffBump.hasCompactSupport b2).comp_left (by simp : Complex.ofRealCLM (0:ℝ) = 0)
    have hs : ContDiff ℝ ∞ (fun x : ℝ => (b2 x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff (f := b2))
    have h1 := congrArg (fun F => F (hb.toSchwartzMap hs)) h
    simp only [TemperedDistribution.delta_apply] at h1
    have h2 : (hb.toSchwartzMap hs) 2 = 0 := h1
    have h3 : b2 2 = 1 := b2.one_of_mem_closedBall (by simp [b2]; norm_num [show (default : ContDiffBump (2:ℝ)).rIn = 1 from rfl])
    have h4 : ((b2 2 : ℝ) : ℂ) = 0 := h2
    rw [h3] at h4
    norm_num at h4
  · intro θ
    rw [TemperedDistribution.delta_apply]
    show truncatedGauss θ 2 = 0
    unfold truncatedGauss
    have : bump (2 : ℝ) = 0 := bump.zero_of_le_dist (by
      simp [bump, show (default : ContDiffBump (0:ℝ)).rOut = 2 from rfl])
    simp [this]
