import OMAStatements.S_mo_452101

theorem OMA.solution : type_of% @OMA.S_mo_452101.main := by
  have hlt : ∀ a b : ℂ, 1 < ‖a‖ → ‖b‖ < ‖a‖ →
      Summable (fun i : ℕ => ‖1 / (a ^ (i + 1) - b ^ (i + 1))‖) := fun a b ha hba => by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
      ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha)).mul_left (‖a‖ - ‖b‖)⁻¹)
    have hpow : ‖b‖ ^ i ≤ ‖a‖ ^ i := pow_le_pow_left₀ (norm_nonneg b) hba.le i
    have hden : (‖a‖ - ‖b‖) * ‖a‖ ^ i ≤ ‖a ^ (i + 1) - b ^ (i + 1)‖ := by
      have h1 : ‖a‖ ^ (i + 1) - ‖b‖ ^ (i + 1) ≤ ‖a ^ (i + 1) - b ^ (i + 1)‖ := by
        simpa only [norm_pow] using norm_sub_norm_le (a ^ (i + 1)) (b ^ (i + 1))
      rw [pow_succ', pow_succ'] at h1; rw [sub_mul]
      linarith [mul_le_mul_of_nonneg_left hpow (norm_nonneg b)]
    have hpos : 0 < (‖a‖ - ‖b‖) * ‖a‖ ^ i := mul_pos (sub_pos.mpr hba) (pow_pos (zero_lt_one.trans ha) i)
    rw [norm_div, norm_one]
    exact (one_div_le_one_div_of_le hpos hden).trans_eq (by rw [one_div, mul_inv_rev, mul_comm, ← inv_pow])
  intro x y hx hy hne
  have hnorm : Summable (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (show (fun i : ℕ => ‖1 / (y ^ (i + 1) - x ^ (i + 1))‖) =
        (fun i : ℕ => ‖1 / (x ^ (i + 1) - y ^ (i + 1))‖) from
        funext fun i => by rw [norm_div, norm_div, norm_sub_rev]) ▸ hlt y x hy h
    · exact hlt x y hx h
  exact ⟨hnorm.of_norm, hnorm⟩
