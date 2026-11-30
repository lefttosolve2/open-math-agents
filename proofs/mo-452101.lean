import OMAStatements.S_mo_452101

private theorem summableBound {x y : ℂ} (hx : 1 < ‖x‖) (hxy : ‖y‖ < ‖x‖) :
    Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
  have hxpos : 0 < ‖x‖ := by linarith
  have hq : ‖x‖⁻¹ < 1 := by simpa using (inv_lt_one_of_one_lt₀ hx)
  have hgeom := (summable_geometric_of_lt_one (inv_nonneg.mpr (norm_nonneg x)) hq).mul_left
    ((‖x‖ - ‖y‖)⁻¹)
  refine hgeom.of_nonneg_of_le (fun i => norm_nonneg _) fun i => ?_
  have hp : ‖y‖ ^ i ≤ ‖x‖ ^ i := pow_le_pow_left₀ (norm_nonneg y) hxy.le _
  have hbound : (‖x‖ - ‖y‖) * ‖x‖ ^ i ≤ ‖x ^ (i + 1) - y ^ (i + 1)‖ := by
    calc
      _ ≤ ‖x ^ (i + 1)‖ - ‖y ^ (i + 1)‖ := by
        simp only [norm_pow]
        rw [pow_succ, pow_succ]
        nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg y)]
      _ ≤ _ := norm_sub_norm_le _ _
  have hpos : 0 < (‖x‖ - ‖y‖) * ‖x‖ ^ i :=
    mul_pos (sub_pos.mpr hxy) (pow_pos hxpos _)
  simpa only [one_div, norm_inv, mul_inv_rev, mul_comm, inv_pow] using
    (inv_anti₀ hpos hbound)

theorem OMA.solution : type_of% @OMA.S_mo_452101.main := by
  intro x y hx hy hne
  have h : Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simpa only [one_div, norm_inv, norm_sub_rev] using summableBound hy hlt
    · exact summableBound hx hgt
  exact ⟨h.of_norm, h⟩
