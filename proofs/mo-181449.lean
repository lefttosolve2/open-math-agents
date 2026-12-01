import OMAStatements.S_mo_181449

open fwdDiff

theorem OMA.solution : type_of% @OMA.S_mo_181449.main := by
  intro d f hf
  have key : f.eval (-1) = ∑ k ∈ Finset.range (d + 1),
      ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ) := by
    have h0 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := f) (n := d + 1)
      (by omega)) (-1)
    rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ'] at h0
    have hterm : ∀ j ∈ Finset.range (d + 1),
        ((-1 : ℤ) ^ (d + 1 - (j + 1)) * ((d + 1).choose (j + 1) : ℤ)) •
          f.eval (-1 + (j + 1) • (1 : ℂ)) =
        -((-1 : ℂ) ^ (d + 1)) * (((d + 1).choose (j + 1) : ℂ) * (-1) ^ j * f.eval (j : ℂ)) := by
      intro j hj
      have hjd : j ≤ d := by
        rw [Finset.mem_range] at hj
        omega
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjd
      have e : j + t + 1 - (j + 1) = t := by omega
      have e2 : (-1 : ℂ) + (j + 1) • (1 : ℂ) = (j : ℂ) := by
        rw [nsmul_eq_mul]
        push_cast
        ring
      rw [e, e2, zsmul_eq_mul]
      push_cast
      have hsq : ((-1 : ℂ) ^ j) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [show (-1 : ℂ) ^ (j + t + 1) = (-1) ^ j * (-1) ^ t * (-1) by ring]
      linear_combination (-(-1 : ℂ) ^ t * ((j + t + 1).choose (j + 1) : ℂ) * f.eval (j : ℂ)) * hsq
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h0
    simp only [Pi.zero_apply, Nat.sub_zero, Nat.choose_zero_right, zero_smul, add_zero,
      Nat.cast_one, mul_one, zsmul_eq_mul] at h0
    push_cast at h0
    have hs2 : ((-1 : ℂ) ^ (d + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    linear_combination (-1 : ℂ) ^ (d + 1) * h0 -
      (f.eval (-1) - ∑ k ∈ Finset.range (d + 1),
        ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ)) * hs2
  refine ⟨key, fun M hM => ?_⟩
  rw [key]
  have hsumN : ∑ k ∈ Finset.range (d + 1), (d + 1).choose (k + 1) = 2 ^ (d + 1) - 1 := by
    have := Nat.sum_range_choose (d + 1)
    rw [Finset.sum_range_succ', Nat.choose_zero_right] at this
    omega
  have hsumC : ∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℝ) = 2 ^ (d + 1) - 1 := by
    have h2 : ((∑ k ∈ Finset.range (d + 1), (d + 1).choose (k + 1) : ℕ) : ℝ) =
        2 ^ (d + 1) - 1 := by
      rw [hsumN, Nat.cast_sub Nat.one_le_two_pow]
      push_cast
      ring
    exact_mod_cast h2
  calc ‖∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ)‖
      ≤ ∑ k ∈ Finset.range (d + 1),
          ‖((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℝ) * M := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
        Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply hM
      rw [Finset.mem_range] at hk
      omega
    _ = (2 ^ (d + 1) - 1) * M := by rw [← Finset.sum_mul, hsumC]
