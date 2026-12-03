import OMAStatements.S_mo_369262

namespace OMA.P_mo_369262

open OMA.S_mo_369262

theorem solution :
    let f : ℝ → ℝ := fun x => 2*x^2
    let x : ℕ → ℝ := fun n => (-3)^n
    (∀ y, f 0 ≤ f y) ∧ x 0 = 1 ∧
    (∀ n, x (n+1) = x n - deriv f (x n)) ∧
    (∀ C : ℝ, 0 < C → ∃ n : ℕ, C * Real.sqrt (n+1) < |x n|) := by
  dsimp only
  refine ⟨fun y => by simp; positivity, by norm_num, ?_, ?_⟩
  · intro n
    have hd : deriv (fun x : ℝ => 2 * x ^ 2) ((-3 : ℝ) ^ n) = 4 * (-3 : ℝ) ^ n := by
      exact (((hasDerivAt_pow 2 ((-3 : ℝ) ^ n)).const_mul 2).congr_deriv (by simp; ring)).deriv
    rw [hd, pow_succ]
    ring
  · intro C hC
    obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
    have hpow : (n : ℝ) + 1 ≤ (3 : ℝ) ^ n := by
      clear hn hC C
      induction n with
      | zero => norm_num
      | succ k ih =>
        push_cast
        rw [pow_succ]
        have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
    refine ⟨n + 1, ?_⟩
    rw [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hsq2 : (C * Real.sqrt (((n + 1 : ℕ) : ℝ) + 1)) ^ 2 < ((3 : ℝ) ^ (n + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hC2 : C ^ 2 < (3 : ℝ) ^ n := lt_trans hn (by linarith)
      have h2n : (((n + 1 : ℕ) : ℝ) + 1) ≤ 2 * (3 : ℝ) ^ n := by push_cast; linarith
      have hmul : C ^ 2 * (((n + 1 : ℕ) : ℝ) + 1) < (3 : ℝ) ^ n * (2 * (3 : ℝ) ^ n) := by
        calc C ^ 2 * (((n + 1 : ℕ) : ℝ) + 1)
            < (3 : ℝ) ^ n * (((n + 1 : ℕ) : ℝ) + 1) := mul_lt_mul_of_pos_right hC2 (by positivity)
          _ ≤ (3 : ℝ) ^ n * (2 * (3 : ℝ) ^ n) := mul_le_mul_of_nonneg_left h2n (by positivity)
      have hsq3 : ((3 : ℝ) ^ (n + 1)) ^ 2 = 9 * ((3 : ℝ) ^ n) ^ 2 := by rw [pow_succ]; ring
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) n]
    nlinarith [mul_nonneg hC.le (Real.sqrt_nonneg (((n + 1 : ℕ) : ℝ) + 1)),
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (n + 1)]

end OMA.P_mo_369262

theorem OMA.solution : type_of% @OMA.S_mo_369262.main := OMA.P_mo_369262.solution
