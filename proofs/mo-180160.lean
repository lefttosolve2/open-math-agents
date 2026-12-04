import OMAStatements.S_mo_180160
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal unitInterval

namespace D7Galton180160
open OMA.S_mo_180160

lemma real_moment (N : ℕ) (p : I) (s : ℝ) :
    (∫ k : ℕ, s^k ∂binomial N p) = (1-(p : ℝ)+(p : ℝ)*s)^N := by
  rw [integral_binomial, ← Nat.range_succ_eq_Iic]
  simp only [smul_eq_mul]
  calc
    (∑ k ∈ Finset.range (N+1), ((N.choose k : ℝ) * (p : ℝ)^k * (1-(p : ℝ))^(N-k)) * s^k) =
        ∑ k ∈ Finset.range (N+1), ((p : ℝ)*s)^k * (1-(p : ℝ))^(N-k) * (N.choose k : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_pow]
      ring
    _ = ((p : ℝ)*s + (1-(p : ℝ)))^N := (add_pow _ _ _).symm
    _ = (1-(p : ℝ)+(p : ℝ)*s)^N := by congr 1; ring

lemma lin_moment (N : ℕ) (p : I) (s : ℝ) (hs : 0 ≤ s) :
    (∫⁻ k : ℕ, ENNReal.ofReal (s^k) ∂binomial N p) =
      ENNReal.ofReal ((1-(p : ℝ)+(p : ℝ)*s)^N) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_binomial (n := N) (p := p) (fun k : ℕ => s^k))
    (Eventually.of_forall (fun k => pow_nonneg hs k))]
  rw [real_moment]

lemma offspring_one_le (n : ℕ) (p : I) {s : ℝ} (hs : 1 ≤ s) : 1 ≤ offspring n p s := by
  have hp : 0 ≤ (p : ℝ) := p.2.1
  have hb : 1 ≤ 1-(p : ℝ)+(p : ℝ)*s := by nlinarith [mul_nonneg hp (sub_nonneg.mpr hs)]
  simpa only [offspring, one_pow] using pow_le_pow_left₀ zero_le_one hb n

lemma pgf (n : ℕ) (p : I) (μ : ℕ → Measure ℕ)
    (h0 : μ 0 = Measure.dirac 1)
    (hstep : ∀ i, μ (i+1) = (μ i).bind (fun k => binomial (n*k) p)) :
    ∀ i : ℕ, ∀ s : ℝ, 1 ≤ s →
      (∫⁻ k : ℕ, ENNReal.ofReal (s^k) ∂μ i) =
        ENNReal.ofReal ((offspring n p)^[i] s) := by
  intro i
  induction i with
  | zero =>
    intro s _hs
    rw [h0]
    simp
  | succ i ih =>
    intro s hs
    have hs0 : 0 ≤ s := zero_le_one.trans hs
    rw [hstep]
    rw [Measure.lintegral_bind
      (measurable_of_countable (fun k : ℕ => binomial (n*k) p)).aemeasurable
      (measurable_of_countable (fun k : ℕ => ENNReal.ofReal (s^k))).aemeasurable]
    calc
      (∫⁻ k : ℕ, ∫⁻ j : ℕ, ENNReal.ofReal (s^j) ∂binomial (n*k) p ∂μ i) =
          ∫⁻ k : ℕ, ENNReal.ofReal ((1-(p : ℝ)+(p : ℝ)*s)^(n*k)) ∂μ i := by
        apply lintegral_congr_ae
        exact Eventually.of_forall (fun k => lin_moment (n*k) p s hs0)
      _ = ENNReal.ofReal ((offspring n p)^[i+1] s) := by
        simpa only [offspring, pow_mul, Function.iterate_succ_apply] using
          ih (offspring n p s) (offspring_one_le n p hs)

lemma whole : ∀ (n : ℕ) (p : I) (μ : ℕ → Measure ℕ),
      μ 0 = Measure.dirac 1 →
      (∀ i, μ (i+1) = (μ i).bind (fun k => binomial (n*k) p)) →
      ∀ (i m : ℕ) (s : ℝ), 1 < s →
        μ i {k | m ≤ k} ≤ ENNReal.ofReal ((offspring n p)^[i] s) /
          ENNReal.ofReal (s^m) := by
  intro n p μ h0 hstep i m s hs
  have hs0 : 0 < s := zero_lt_one.trans hs
  calc
    μ i {k | m ≤ k} ≤ μ i {k | ENNReal.ofReal (s^m) ≤ ENNReal.ofReal (s^k)} := by
      apply measure_mono
      intro k hk
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hs.le hk)
    _ ≤ (∫⁻ k : ℕ, ENNReal.ofReal (s^k) ∂μ i) / ENNReal.ofReal (s^m) := by
      apply meas_ge_le_lintegral_div
        (measurable_of_countable (fun k : ℕ => ENNReal.ofReal (s^k))).aemeasurable
      · positivity
      · exact ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((offspring n p)^[i] s) / ENNReal.ofReal (s^m) := by
      rw [pgf n p μ h0 hstep i s hs.le]

end D7Galton180160

theorem OMA.solution : type_of% @OMA.S_mo_180160.main := D7Galton180160.whole
