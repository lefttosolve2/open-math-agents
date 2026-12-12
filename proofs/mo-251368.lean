import OMAStatements.S_mo_251368

-- Credit: @Oceanswave
/-! Direct proof of `mo-251368`: `∑_{n ≥ 1} z^{H_n}` converges iff `z < exp(-1)` for `z > 0`. -/

theorem OMA.solution : type_of% @OMA.S_mo_251368.main := by
  intro z hz
  constructor
  · intro hsum
    by_contra hge
    push Not at hge
    have hle : ∀ n : ℕ, Real.exp (-1) * (1 / ((n + 1 : ℕ) : ℝ)) ≤ z ^ ((harmonic (n + 1) : ℚ) : ℝ) := fun n => by
      have hH : ((harmonic (n + 1) : ℚ) : ℝ) ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) := harmonic_le_one_add_log (n + 1)
      have hH0 : (0 : ℝ) ≤ ((harmonic (n + 1) : ℚ) : ℝ) :=
        (Real.log_nonneg (Nat.one_le_cast.mpr (show 1 ≤ n + 1 + 1 by omega))).trans
          (log_add_one_le_harmonic (n + 1))
      calc Real.exp (-1) * (1 / ((n + 1 : ℕ) : ℝ))
          = Real.exp (-1) * Real.exp (-Real.log ((n + 1 : ℕ) : ℝ)) := by
            rw [Real.exp_neg (Real.log ((n + 1 : ℕ) : ℝ)), Real.exp_log (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity), one_div]
        _ = Real.exp (-(1 + Real.log ((n + 1 : ℕ) : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-((harmonic (n + 1) : ℚ) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-1) ^ ((harmonic (n + 1) : ℚ) : ℝ) := by rw [Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp]; congr 1; ring
        _ ≤ z ^ ((harmonic (n + 1) : ℚ) : ℝ) := Real.rpow_le_rpow (Real.exp_pos (-1)).le hge hH0
    have hdiv : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) := by
      refine ((Summable.of_nonneg_of_le (fun n => by positivity) hle hsum).mul_left (Real.exp 1)).congr fun n => ?_
      rw [← mul_assoc, ← Real.exp_add, show (1 : ℝ) + -1 = 0 by ring, Real.exp_zero, one_mul]
    exact Real.not_summable_one_div_natCast ((_root_.summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).mp hdiv)
  · intro hlt
    have hlog : Real.log z < -1 := (Real.log_lt_iff_lt_exp hz).mpr hlt
    have hle : ∀ n : ℕ, z ^ ((harmonic (n + 1) : ℚ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ Real.log z := fun n => by
      rw [Real.rpow_def_of_pos hz, Real.rpow_def_of_pos (show (0 : ℝ) < ((n + 2 : ℕ) : ℝ) by positivity)]
      refine Real.exp_le_exp.mpr ?_
      rw [mul_comm (Real.log ((n + 2 : ℕ) : ℝ))]
      exact mul_le_mul_of_nonpos_left (log_add_one_le_harmonic (n + 1)) (by linarith)
    exact Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg hz.le _) hle
      ((_root_.summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ Real.log z) 2).mpr (Real.summable_nat_rpow.mpr hlog))
