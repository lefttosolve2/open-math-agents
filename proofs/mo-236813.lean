import OMAStatements.S_mo_236813

theorem OMA.solution : type_of% @OMA.S_mo_236813.main := by
  intro n ε hn hε
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn'
  let a : ℝ := (n : ℝ) * ε
  have ha : 0 < a := mul_pos hn_pos hε
  let f : ℝ → ℝ := fun E => ((n : ℝ) - 1) * Real.log E - E
  change deriv (deriv f) a = -((n : ℝ) - 1) / a ^ 2 ∧
    |deriv (deriv f) a| ≤ 1 / ((n : ℝ) * ε ^ 2)
  have hfirst (E : ℝ) (hE : 0 < E) : deriv f E = ((n : ℝ) - 1) * E⁻¹ - 1 :=
    (((Real.hasDerivAt_log hE.ne').const_mul ((n : ℝ) - 1)).sub (hasDerivAt_id E)).deriv
  have hinv : HasDerivAt (fun E : ℝ => ((n : ℝ) - 1) * E⁻¹ - 1)
      (-((n : ℝ) - 1) / a ^ 2) a := by
    simpa only [sub_zero, div_eq_mul_inv, neg_mul, mul_neg] using
      (((hasDerivAt_inv ha.ne').const_mul ((n : ℝ) - 1)).sub_const 1)
  have hsecond : deriv (deriv f) a = -((n : ℝ) - 1) / a ^ 2 :=
    (hinv.congr_of_eventuallyEq ((eventually_gt_nhds ha).mono hfirst)).deriv
  refine ⟨hsecond, ?_⟩
  have hnonpos : -((n : ℝ) - 1) / a ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hn')) (sq_nonneg a)
  rw [hsecond, abs_of_nonpos hnonpos, neg_div, neg_neg]
  apply (div_le_div_iff₀ (show 0 < a ^ 2 by positivity)
    (show 0 < (n : ℝ) * ε ^ 2 by positivity)).2
  calc
    ((n : ℝ) - 1) * ((n : ℝ) * ε ^ 2) ≤ (n : ℝ) * ((n : ℝ) * ε ^ 2) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)
    _ = 1 * a ^ 2 := by dsimp [a]; ring
