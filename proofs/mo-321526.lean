import OMAStatements.S_mo_321526
import Mathlib.Tactic.Ring

open scoped RealInnerProductSpace
open Submodule

theorem OMA.solution : type_of% @OMA.S_mo_321526.main := by
  intro I X Y _ _ _ _ _ T E K _ M δ hm hd sup grid
  let A := T.comp K.subtypeL
  constructor
  · exact A.opNorm_le_bound (norm_nonneg T) (fun u => T.le_opNorm u.val)
  · apply T.opNorm_le_bound (add_nonneg (norm_nonneg A) (mul_nonneg hm hd))
    intro x
    let r := x - K.starProjection x
    have rr : ‖r‖ ≤ ‖x‖ := by
      unfold r
      rw [← starProjection_orthogonal_val]
      exact Kᗮ.norm_starProjection_apply_le _
    have est : ‖T r‖ ≤ M * (‖x‖ * δ) := by
      apply sup _ _ (mul_nonneg (norm_nonneg _) hd)
      intro i
      obtain ⟨y,hy,hδ⟩ := grid i
      have zero : ⟪r,y⟫ = 0 := starProjection_inner_eq_zero x y hy
      have h := (norm_inner_le_norm (𝕜 := ℝ) r (E i-y)).trans
        (mul_le_mul rr hδ (norm_nonneg _) (norm_nonneg _))
      rwa [inner_sub_right, zero, sub_zero] at h
    have est' : ‖T (K.starProjection x)‖ ≤ ‖A‖ * ‖x‖ :=
      (A.le_opNorm (K.orthogonalProjectionOnto x)).trans
        (mul_le_mul_of_nonneg_left (K.norm_orthogonalProjectionOnto_apply_le x) (norm_nonneg _))
    calc
      ‖T x‖ = ‖T r + T (K.starProjection x)‖ := by
        unfold r
        rw [← map_add, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add est est')
      _ = (‖A‖ + M*δ)*‖x‖ := by ring
