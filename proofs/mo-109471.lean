import OMAStatements.S_mo_109471

namespace OMA.P_mo_109471

open scoped RealInnerProductSpace

theorem solution : type_of% @OMA.S_mo_109471.main := by
  intro H _ _ b x c hb
  have hnorm_ne : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have hbv : ⟪b, (c / ‖b‖ ^ 2) • b⟫ = c := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ c hnorm_ne]
  refine ⟨hbv, fun hbx => ?_⟩
  let v := (c / ‖b‖ ^ 2) • b
  have horth : ⟪v, x - v⟫ = 0 := by
    simp only [v, inner_smul_left, inner_sub_right, RCLike.conj_to_real]
    rw [hbx, hbv]
    ring
  have hx : x = v + (x - v) := by abel
  conv_lhs => rw [hx]
  rw [norm_add_sq_real, horth]
  ring

end OMA.P_mo_109471

theorem OMA.solution : type_of% @OMA.S_mo_109471.main :=
  OMA.P_mo_109471.solution
