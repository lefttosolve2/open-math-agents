import OMAStatements.S_mo_200221
import Mathlib

open Metric Set

theorem OMA.solution : type_of% @OMA.S_mo_200221.main := by
  intro R _ _ _
  let U := ball (0 : R) 1
  let B := closedBall (0 : R) 1
  have hUB : closure U ⊆ B := closure_minimal ball_subset_closedBall isClosed_closedBall
  have h1B : (1 : R) ∈ B := by simp [B]
  have h1U : (1 : R) ∉ U := by simp [U]
  have scale (x c : R) (hc : ‖c‖ ≤ 1) (hx : x ∈ closure U) :
      x * c ∈ closure U := by
    have hmap : MapsTo (fun z : R => z * c) U U := by
      intro z hz
      change z * c ∈ ball 0 1
      rw [mem_ball_zero_iff, norm_mul]
      have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      exact (mul_le_of_le_one_right (norm_nonneg z) hc).trans_lt hz'
    exact (hmap.closure (continuous_id.mul continuous_const)) hx
  have hiff : closure U = B ↔ (1 : R) ∈ closure U := by
    constructor
    · intro h
      rwa [h]
    · intro h
      apply Subset.antisymm hUB
      intro x hx
      have hxn : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
      simpa using scale 1 x hxn h
  refine ⟨hiff, fun hu => hiff.trans ?_⟩
  constructor
  · intro h hclosed
    apply h1U
    have he : closure U = U := hclosed.closure_eq
    rwa [he] at h
  · intro h
    have hne : ¬ closure U ⊆ U := fun hsub =>
      h (closure_eq_iff_isClosed.mp (Subset.antisymm hsub subset_closure))
    obtain ⟨x, hx, hxU⟩ := not_subset.mp hne
    have hxn : ‖x‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp (hUB hx))
        (le_of_not_gt fun hy => hxU (mem_ball_zero_iff.mpr hy))
    obtain ⟨u, rfl⟩ := hu x hxn
    have hinv : ‖((u⁻¹ : Rˣ) : R)‖ = 1 := by
      have hn := norm_mul (u : R) ((u⁻¹ : Rˣ) : R)
      rw [u.mul_inv, norm_one, hxn, one_mul] at hn
      exact hn.symm
    simpa using scale (u : R) ↑(u⁻¹) hinv.le hx
