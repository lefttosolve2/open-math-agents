import OMAStatements.S_mo_337793

open Filter Real Topology

theorem OMA.solution : type_of% @OMA.S_mo_337793.main := by
  have hconj : |goldenConj| < 1 := by
    have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [abs_of_neg goldenConj_neg, goldenConj]
    nlinarith [Real.sqrt_nonneg (5 : ℝ)]
  have hpow : Tendsto (fun n : ℕ => goldenConj ^ (3 * n)) atTop (𝓝 0) := by
    simp only [pow_mul]
    apply tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hconj (by decide)
  have hlimit : Tendsto (fun n : ℕ => cos (π / √5 * goldenConj ^ (3 * n))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using continuous_cos.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul hpow :
        Tendsto (fun n : ℕ => π / √5 * goldenConj ^ (3 * n)) atTop (𝓝 (π / √5 * 0)))
  convert hlimit using 1
  funext n
  obtain ⟨m, hm⟩ : 2 ∣ Nat.fib (3 * n) := by
    have h3 : 3 ∣ 3 * n := dvd_mul_right _ _
    simpa [show Nat.fib 3 = 2 by decide] using Nat.fib_dvd 3 (3 * n) h3
  have hf : (Nat.fib (3 * n) : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
  have hs : √(5 : ℝ) ≠ 0 := by positivity
  have heq : π / √5 * goldenRatio ^ (3 * n) =
      π / √5 * goldenConj ^ (3 * n) + (m : ℤ) * (2 * π) := by
    have h := coe_fib_eq (3 * n)
    rw [hf, eq_div_iff hs] at h
    rw [show goldenRatio ^ (3 * n) = goldenConj ^ (3 * n) + 2 * m * √5 by linarith]
    push_cast
    field_simp
  rw [heq, cos_add_int_mul_two_pi]
