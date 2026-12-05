import OMAStatements.S_mo_181824

namespace OMA.P_mo_181824

theorem solution : type_of% @OMA.S_mo_181824.main := by
  intro a b hab
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hnorm_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr hne
  refine ⟨fun x => ?_, ?_, ?_⟩
  · rw [inner_sub_left, sub_pos]
  · refine ⟨(‖a - b‖⁻¹) • (a - b), ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
    · rw [gt_iff_lt, ← sub_pos, ← inner_sub_left, inner_smul_right, real_inner_self_eq_norm_sq]
      positivity
  · refine ⟨(-(‖a - b‖⁻¹)) • (a - b), ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    · rw [← sub_pos, ← inner_sub_left, inner_smul_right, ← neg_sub a b, inner_neg_left,
        real_inner_self_eq_norm_sq, mul_neg, neg_mul, neg_neg]
      positivity

end OMA.P_mo_181824

theorem OMA.solution : type_of% @OMA.S_mo_181824.main :=
  OMA.P_mo_181824.solution
