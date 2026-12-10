import OMAStatements.S_mo_198658

open OMA.S_mo_198658

theorem OMA.solution : type_of% @OMA.S_mo_198658.main := by
  intro A _ _ _ a b h
  have hc (n : ℕ) : b * a ^ (n + 1) - a ^ (n + 1) * b =
      ((n : ℝ) + 1) • a ^ n := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      calc
        b * a ^ (n + 1 + 1) - a ^ (n + 1 + 1) * b =
            (b * a ^ (n + 1) - a ^ (n + 1) * b) * a +
              a ^ (n + 1) * (b * a - a * b) := by
                rw [pow_succ a (n + 1)]
                noncomm_ring
        _ = ((n : ℝ) + 1) • a ^ (n + 1) + a ^ (n + 1) := by
              rw [ih, h, mul_one, smul_mul_assoc, ← pow_succ]
        _ = (((n + 1 : ℕ) : ℝ) + 1) • a ^ (n + 1) := by
              simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  have hn (n : ℕ) : 0 < ‖a ^ n‖ := by
    induction n with
    | zero => simpa using (norm_pos_iff.mpr (one_ne_zero : (1 : A) ≠ 0))
    | succ n ih =>
      apply norm_pos_iff.mpr
      intro hz
      have he := congrArg (fun x : A => ‖x‖) (hc n)
      rw [hz, mul_zero, zero_mul, sub_zero, norm_zero, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)] at he
      have hp : 0 < (n : ℝ) + 1 := by positivity
      exact (ne_of_gt (mul_pos hp ih)) he.symm
  obtain ⟨n, hnlarge⟩ := exists_nat_gt (2 * ‖b‖ * ‖a‖)
  have hbnd : ((n : ℝ) + 1) * ‖a ^ n‖ ≤
      (2 * ‖b‖ * ‖a‖) * ‖a ^ n‖ := by
    calc
      ((n : ℝ) + 1) * ‖a ^ n‖ = ‖b * a ^ (n + 1) - a ^ (n + 1) * b‖ := by
        rw [hc, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ ‖b * a ^ (n + 1)‖ + ‖a ^ (n + 1) * b‖ := norm_sub_le _ _
      _ ≤ ‖b‖ * ‖a ^ (n + 1)‖ + ‖a ^ (n + 1)‖ * ‖b‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = (2 * ‖b‖) * ‖a ^ (n + 1)‖ := by ring
      _ ≤ (2 * ‖b‖) * (‖a ^ n‖ * ‖a‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [pow_succ]
        exact norm_mul_le _ _
      _ = (2 * ‖b‖ * ‖a‖) * ‖a ^ n‖ := by ring
  have hh := le_of_mul_le_mul_right hbnd (hn n)
  linarith
