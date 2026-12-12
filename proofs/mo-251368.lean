import OMAStatements.S_mo_251368

theorem OMA.solution : type_of% @OMA.S_mo_251368.main := by
  intro z hz
  have lower (n : ℕ) : Real.log ↑(n + 1) ≤ (harmonic (n + 1) : ℝ) := by
    refine le_trans (Real.log_le_log (by positivity) ?_) (log_add_one_le_harmonic (n + 1))
    exact_mod_cast (Nat.le_succ (n + 1))
  constructor
  · intro hs
    by_contra! h
    have hlog : -1 ≤ Real.log z := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (-1)) h
    have hsum : Summable (fun n : ℕ => Real.exp (-1) * ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) := by
      refine hs.of_nonneg_of_le (fun n => by positivity) ?_
      intro n
      have hnonneg : 0 ≤ (harmonic (n + 1) : ℝ) := by
        refine (Real.log_nonneg ?_).trans (lower n)
        exact_mod_cast (Nat.succ_pos n)
      rw [Real.rpow_def_of_pos (by positivity : 0 < ((n + 1 : ℕ) : ℝ)),
        ← Real.exp_add, Real.rpow_def_of_pos hz, Real.exp_le_exp]
      calc
        -1 + Real.log ↑(n + 1) * (-1) ≤ -1 * (harmonic (n + 1) : ℝ) := by
          linarith [harmonic_le_one_add_log (n + 1)]
        _ ≤ Real.log z * (harmonic (n + 1) : ℝ) := mul_le_mul_of_nonneg_right hlog hnonneg
    have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) := by
      simpa [← mul_assoc, ne_of_gt (Real.exp_pos (-1))] using
        hsum.mul_left (Real.exp (-1))⁻¹
    exact (lt_irrefl (-1 : ℝ)) (Real.summable_nat_rpow.mp ((summable_nat_add_iff 1).mp hshift))
  · intro h
    have hlog : Real.log z < -1 := by
      simpa only [Real.log_exp] using Real.log_lt_log hz h
    have hsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ Real.log z) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hlog)
    refine hsum.of_nonneg_of_le (fun n => by positivity) ?_
    intro n
    rw [Real.rpow_def_of_pos hz,
      Real.rpow_def_of_pos (by positivity : 0 < ((n + 1 : ℕ) : ℝ)), Real.exp_le_exp, mul_comm (Real.log z)]
    exact mul_le_mul_of_nonpos_right (lower n) (by linarith)
