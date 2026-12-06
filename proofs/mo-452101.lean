import OMAStatements.S_mo_452101

private lemma summable_norm_case (x y : ℂ) (hx : 1 < ‖x‖) (hy : 1 < ‖y‖) (hxy : ‖y‖ < ‖x‖) :
    Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
  let r : ℝ := ‖y‖ / ‖x‖
  have hx0 : 0 < ‖x‖ := by linarith
  have hy0 : 0 < ‖y‖ := by linarith
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one hx0).mpr hxy
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : Summable (fun i : ℕ => (1 - r)⁻¹ * (‖x‖⁻¹) ^ (i + 1)) := by
    have hbase : Summable (fun i : ℕ => (‖x‖⁻¹) ^ i) :=
      summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hx)
    have hshift : Summable (fun i : ℕ => (‖x‖⁻¹) ^ (i + 1)) := by
      simpa only [pow_succ'] using hbase.mul_left ‖x‖⁻¹
    exact hshift.mul_left (1 - r)⁻¹
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hgeom
  have hpow : ‖y‖ ^ (i + 1) ≤ r * ‖x‖ ^ (i + 1) := by
    have hrpow : r ^ (i + 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1.le (by omega)
    rw [pow_one] at hrpow
    have hmul : ‖y‖ ^ (i + 1) = r ^ (i + 1) * ‖x‖ ^ (i + 1) := by
      dsimp [r]
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hx0.ne')]
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hrpow (pow_nonneg hx0.le _)
  have hlow : (1 - r) * ‖x‖ ^ (i + 1) ≤ ‖x ^ (i + 1) - y ^ (i + 1)‖ := by
    have htri := norm_sub_norm_le (x ^ (i + 1)) (y ^ (i + 1))
    rw [norm_pow, norm_pow] at htri
    linarith
  have hlow_pos : 0 < (1 - r) * ‖x‖ ^ (i + 1) := mul_pos h1r (pow_pos hx0 _)
  rw [norm_div, norm_one]
  calc 1 / ‖x ^ (i + 1) - y ^ (i + 1)‖
    _ ≤ 1 / ((1 - r) * ‖x‖ ^ (i + 1)) := one_div_le_one_div_of_le hlow_pos hlow
    _ = (1 - r)⁻¹ * (‖x‖⁻¹) ^ (i + 1) := by
      rw [one_div, mul_inv, ← inv_pow]

theorem OMA.solution : type_of% @OMA.S_mo_452101.main := by
  intro x y hx hy hne
  have hnorm_sum : Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs := summable_norm_case y x hy hx hlt
      refine hs.congr fun i => ?_
      rw [norm_div, norm_div, norm_sub_rev]
    · exact summable_norm_case x y hx hy hgt
  exact ⟨Summable.of_norm hnorm_sum, hnorm_sum⟩
