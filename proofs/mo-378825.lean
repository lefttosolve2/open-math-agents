import OMAStatements.S_mo_378825
import Mathlib.Tactic.Linarith

open Submodule
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_378825.main := by
  intro H _ _ _ F D
  let K := D.topologicalClosure
  let : CompleteSpace K := D.isClosed_topologicalClosure.completeSpace_coe
  let U := F - K.starProjection F
  have data : U-F ∈ K := by
    unfold U
    rw [sub_right_comm, sub_self, zero_sub]
    exact K.neg_mem (K.starProjection_apply_mem F)
  have orth : U ∈ Kᗮ := sub_starProjection_mem_orthogonal F
  have diff (V) (hV : V-F ∈ K) : V-U ∈ K := by
    simpa using K.sub_mem hV data
  have energy (V) (hV : V-F ∈ K) : ‖V‖^2 = ‖U‖^2 + ‖V-U‖^2 := by
    have eq := (norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero (V-U) U).mpr
      (orth _ (diff V hV))
    rw [sub_add_cancel, add_comm] at eq
    simpa only [sq] using eq
  refine ⟨U,data,energy,?_⟩
  intro V hV
  constructor
  · have eq : Kᗮ = Dᗮ := D.orthogonal_closure
    change V ∈ Dᗮ ↔ V = U
    rw [← eq]
    constructor
    · intro hv
      have zero := (Kᗮ.sub_mem hv orth) _ (diff V hV)
      exact sub_eq_zero.mp (inner_self_eq_zero.mp zero)
    · rintro rfl
      exact orth
  · constructor
    · intro minimal
      have z : ‖V-U‖^2 = 0 := by
        linarith [minimal U data, energy V hV, sq_nonneg ‖V-U‖]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))
    · rintro rfl Z hZ
      linarith [energy Z hZ, sq_nonneg ‖Z-U‖]
