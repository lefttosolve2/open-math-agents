import OMAStatements.S_mo_201098

open OMA.S_mo_201098 Real

-- Both series solve F(x) + F(x²) = x, so their difference changes sign at each step.
theorem OMA.solution : type_of% @OMA.S_mo_201098.main := by
  intro a ha ha'
  suffices Function.Antiperiodic (fun h : ℝ => d (a ^ ((2 : ℝ) ^ h))) 1 by
    simpa using this.periodic_two_mul
  intro h
  dsimp only
  have step := rpow_mul_natCast ha.le ((2 : ℝ) ^ h) 2
  norm_num at step
  rw [rpow_add (by norm_num : (0 : ℝ) < 2), rpow_one, step]
  let x := a ^ ((2 : ℝ) ^ h)
  have hx : 0 < x := by unfold x; positivity
  have lt : x < 1 := rpow_lt_one ha.le ha' (by positivity)
  have hf : f x = x - f (x ^ 2) := by
    have s : Summable (fun k : ℕ => (-1 : ℝ) ^ k * x ^ (2 ^ k)) := by
      refine .of_norm_bounded (summable_geometric_of_lt_one hx.le lt) fun k => ?_
      simpa [norm_mul, norm_pow, abs_of_pos hx] using
        pow_le_pow_of_le_one hx.le lt.le (Nat.lt_two_pow_self (n := k)).le
    unfold f
    rw [s.tsum_eq_zero_add]
    simp [pow_succ' (2 : ℕ), pow_succ (-1 : ℝ), ← pow_mul, tsum_neg, sub_eq_add_neg]
  have s (y : ℝ) : Summable (fun j : ℕ => log y ^ j / (j.factorial * (1 + 2 ^ j))) := by
    refine .of_norm_bounded (summable_pow_div_factorial |log y|) fun j => ?_
    rw [norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity :
      0 < (j.factorial : ℝ) * (1 + 2 ^ j)), ← div_div]
    apply div_le_self
    · positivity
    · simp
  have hg : g x + g (x ^ 2) = x := by
    unfold g
    rw [← (s x).tsum_add (s (x ^ 2))]
    have e := (NormedSpace.expSeries_div_hasSum_exp (log x)).tsum_eq
    rw [← exp_eq_exp_ℝ, exp_log hx] at e
    refine Eq.trans (tsum_congr fun j => ?_) e
    rw [log_pow, mul_pow]
    push_cast
    field_simp
  change d (x ^ 2) = -d x
  unfold d
  linarith
