import OMAStatements.S_mo_203891

open OMA.S_mo_203891 in
theorem OMA.solution : type_of% @OMA.S_mo_203891.main := by
  intro s t hs ht ht0
  have h1 : deriv (fun w : ℂ => w ^ 2) s = 2 * s := by simp
  have h2 : deriv (fun _ : ℂ => t) s = 0 := by simp
  have h3 : deriv (id : ℂ → ℂ) s = 1 := by simp
  have n1 : ‖s ^ 2 * 0 - t * (2 * s)‖ ^ 2 = 4 * ‖t‖ ^ 2 * ‖s‖ ^ 2 := by
    simp only [mul_zero, zero_sub, norm_neg, norm_mul, mul_pow]
    norm_num
    ring
  have n2 : ‖s ^ 2 * 1 - s * (2 * s)‖ ^ 2 = (‖s‖ ^ 2) ^ 2 := by
    have : s ^ 2 * 1 - s * (2 * s) = -(s ^ 2) := by ring
    rw [this, norm_neg, norm_pow]
  have n3 : ‖t * 1 - s * 0‖ ^ 2 = ‖t‖ ^ 2 := by simp
  have n4 : ‖s ^ 2‖ = ‖s‖ ^ 2 := norm_pow s 2
  have e : stretch (fun w => w ^ 2) (fun _ => t) id s =
      (1 + ‖s‖ ^ 2) ^ 2 * (4 * ‖t‖ ^ 2 * ‖s‖ ^ 2 + (‖s‖ ^ 2) ^ 2 + ‖t‖ ^ 2) /
        ((‖s‖ ^ 2) ^ 2 + ‖t‖ ^ 2 + ‖s‖ ^ 2) ^ 2 := by
    unfold stretch
    rw [h1, h2, h3]
    simp only [id]
    rw [n1, n2, n3, n4]
  rw [e]
  have hr0 : 0 ≤ ‖s‖ ^ 2 := by positivity
  have hr1 : ‖s‖ ^ 2 ≤ 1 := by
    have := norm_nonneg s
    nlinarith
  have hT0 : 0 < ‖t‖ ^ 2 := by
    have := norm_pos_iff.mpr ht0
    positivity
  have hT1 : ‖t‖ ^ 2 ≤ 1 := by
    have := norm_nonneg t
    nlinarith
  generalize ‖s‖ ^ 2 = r at *
  generalize ‖t‖ ^ 2 = T at *
  have hb : 0 ≤ 9 * (1 + r) ^ 2 * (1 + 4 * r) - 2 * r * (1 + r) - T := by
    nlinarith [pow_nonneg hr0 3, sq_nonneg r]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hT0.le hb, sq_nonneg (r * (1 + r))]
