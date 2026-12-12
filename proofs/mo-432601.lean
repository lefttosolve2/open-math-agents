import OMAStatements.S_mo_432601
import Mathlib
open Asymptotics Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_432601.main := by
  intro n k
  refine ⟨fun x => (‖x‖ ^ 2) ^ (k + 1), fun x => -(‖x‖ ^ 2) ^ (k + 1), ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_norm_sq ℝ).pow _
  · exact ((contDiff_norm_sq ℝ).pow _).neg
  · have h1 : (fun x : EuclideanSpace ℝ (Fin n) => 2 * ‖x‖ ^ (k + 2)) =o[𝓝 0] (fun _ => (1:ℝ)) := by
      rw [isLittleO_one_iff]
      have : Tendsto (fun x : EuclideanSpace ℝ (Fin n) => 2 * ‖x‖ ^ (k + 2)) (𝓝 0)
          (𝓝 (2 * ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ (k + 2))) :=
        tendsto_const_nhds.mul ((continuous_norm.tendsto _).pow _)
      rw [norm_zero, zero_pow (by omega), mul_zero] at this
      exact this
    have h2 := h1.mul_isBigO (isBigO_refl (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ k) (𝓝 0))
    refine h2.congr (fun x => ?_) (fun x => ?_)
    · ring
    · ring
  · intro x hx
    have : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [norm_zero]
    rw [zero_pow two_ne_zero, zero_pow (Nat.succ_ne_zero k)]
    positivity
  · intro x hx
    have : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [norm_zero]
    rw [zero_pow two_ne_zero, zero_pow (Nat.succ_ne_zero k), neg_zero]
    have : 0 < (‖x‖ ^ 2) ^ (k + 1) := by positivity
    linarith
