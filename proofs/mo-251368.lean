import OMAStatements.S_mo_251368

open OMA.S_mo_251368

theorem OMA.solution : type_of% @OMA.S_mo_251368.main := by
  intro z hz
  have hp (p : ℝ) (k : ℕ) :
      Summable (fun n : ℕ => ((n + k : ℕ) : ℝ) ^ p) ↔ p < -1 :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ p) k).trans
      Real.summable_nat_rpow
  have hlower (n : ℕ) :
      Real.log ((n + 2 : ℕ) : ℝ) ≤ (harmonic (n + 1) : ℝ) := by
    simpa only [Nat.add_assoc] using log_add_one_le_harmonic (n + 1)
  constructor
  · intro hs
    by_contra h
    have hzlog : (-1 : ℝ) ≤ Real.log z :=
      (Real.le_log_iff_exp_le hz).2 (le_of_not_gt h)
    have hcomp : Summable (fun n : ℕ =>
        Real.exp (-1) * ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
      · positivity
      · have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hH : (0 : ℝ) ≤ (harmonic (n + 1) : ℝ) :=
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 2 by omega))).trans (hlower n)
        have hu := harmonic_le_one_add_log (n + 1)
        rw [Real.rpow_def_of_pos hn, ← Real.exp_add, Real.rpow_def_of_pos hz]
        apply Real.exp_le_exp.mpr
        calc
          (-1 : ℝ) + Real.log ((n + 1 : ℕ) : ℝ) * (-1) ≤
              (-1) * (harmonic (n + 1) : ℝ) := by linarith
          _ ≤ Real.log z * (harmonic (n + 1) : ℝ) :=
            mul_le_mul_of_nonneg_right hzlog hH
    have hdiv := (summable_mul_left_iff (Real.exp_ne_zero (-1))).1 hcomp
    exact (lt_irrefl (-1 : ℝ)) ((hp (-1) 1).1 hdiv)
  · intro h
    have hzlog : Real.log z < -1 := (Real.log_lt_iff_lt_exp hz).2 h
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      ((hp (Real.log z) 2).2 hzlog)
    · exact Real.rpow_nonneg hz.le _
    · have hn : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      rw [Real.rpow_def_of_pos hz, Real.rpow_def_of_pos hn]
      apply Real.exp_le_exp.mpr
      rw [mul_comm (Real.log ((n + 2 : ℕ) : ℝ))]
      exact mul_le_mul_of_nonpos_left (hlower n) (by linarith)
