import OMAStatements.S_mo_180160

open OMA.S_mo_180160 MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

private theorem binomial_pgf (N : ℕ) (p : I) {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ k, ENNReal.ofReal (s^k) ∂binomial N p) =
      ENNReal.ofReal ((1 - (p : ℝ) + (p : ℝ) * s)^N) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_binomial _)
    (Filter.Eventually.of_forall fun k => pow_nonneg hs k), integral_binomial, add_comm (1 - (p : ℝ)) ((p : ℝ) * s),
    add_pow]
  have hI : Finset.Iic N = Finset.range (N + 1) := by ext k; simp
  rw [hI]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [smul_eq_mul, mul_pow]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_180160.main := by
  intro n p μ h0 hsucc
  have hpgf (i : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      (∫⁻ k, ENNReal.ofReal (s^k) ∂μ i) = ENNReal.ofReal ((offspring n p)^[i] s) := by
    induction i generalizing s with
    | zero => simp [h0, lintegral_dirac]
    | succ i ih =>
      rw [hsucc, Measure.lintegral_bind (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aemeasurable]
      simp_rw [binomial_pgf _ _ hs, pow_mul]
      change (∫⁻ k, ENNReal.ofReal ((offspring n p s)^k) ∂μ i) = _
      have hnonneg : 0 ≤ offspring n p s := pow_nonneg
        (add_nonneg (sub_nonneg.mpr p.property.2) (mul_nonneg p.property.1 hs)) _
      rw [ih (offspring n p s) hnonneg, Function.iterate_succ_apply]
  intro i m s hs
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [← hpgf i s hs0.le]
  apply le_trans (measure_mono ?_)
    (meas_ge_le_lintegral_div (measurable_of_countable _).aemeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hs0 _)) ENNReal.ofReal_ne_top)
  intro k hk
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hs.le hk)
