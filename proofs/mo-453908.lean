import OMAStatements.S_mo_453908

open Complex Finset MeasureTheory
open OMA.S_mo_453908

private theorem expansion (s : ℂ) (a : ℝ) (k : ℕ) (hs : 0 < s.re) :
    transform s a k = ∑ j ∈ range (k+1), (-1 : ℂ)^j * k.choose j * scaledLower (s+j) a := by
  let f (j : ℕ) (x : ℝ) := (x : ℂ) ^ (s+j-1) * exp (I * a * x)
  have hf (j : ℕ) : IntervalIntegrable (f j) volume 0 1 := by
    apply IntervalIntegrable.mul_continuousOn
    · apply intervalIntegral.intervalIntegrable_cpow'
      simp
      positivity
    · fun_prop
  unfold transform scaledLower
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (fun j _ => (hf j).const_mul ((-1 : ℂ)^j * k.choose j))]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with x hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have shift (j : ℕ) : (x : ℂ) ^ (s+j-1) = (x : ℂ) ^ (s-1) * (x : ℂ)^j := by
    rw [show s+j-1 = (s-1)+(j : ℂ) by ring, cpow_add _ _ hx', cpow_natCast]
  dsimp only [f]
  simp_rw [shift]
  rw [show (1-(x : ℂ)) = - (x : ℂ) + 1 by ring, add_pow, mul_sum, sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [neg_eq_neg_one_mul, mul_pow]
  simp only [one_pow, mul_one]
  ring

private noncomputable def coeff (a : ℝ) (n : ℕ) : ℂ :=
  exp (I * a) * (- (I * a))^n / n.factorial

private theorem coeff_norm (a : ℝ) (n : ℕ) :
    ‖coeff a n‖ = |a|^n / n.factorial := by
  simp [coeff, norm_pow, Complex.norm_exp]

private theorem series (s : ℂ) (a : ℝ) (k : ℕ) (hs : 0 < s.re) :
    HasSum (fun n => coeff a n * betaIntegral s ((n+k : ℕ) + 1)) (transform s a k) := by
  let F (n : ℕ) (x : ℝ) := coeff a n * ((x : ℂ)^(s-1) * (1-(x : ℂ))^(n+k))
  let b (n : ℕ) := |a|^n / (n.factorial : ℝ)
  have hb : HasSum b (Real.exp |a|) := by
    simpa [b, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp |a|
  have hi : IntervalIntegrable (fun x : ℝ => (x : ℂ)^(s-1)) volume 0 1 := by
    apply intervalIntegral.intervalIntegrable_cpow'
    simpa using hs
  have h : HasSum (fun n => ∫ x : ℝ in 0..1, F n x) (transform s a k) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n x => ‖(x : ℂ)^(s-1)‖ * b n)
    · intro n
      dsimp [F]
      fun_prop
    · intro n
      filter_upwards with x hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      have h1 : ‖1-(x : ℂ)‖ ≤ 1 := by
        rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.2)]
        linarith [hx.1]
      dsimp only [F, b]
      simp only [norm_mul, norm_pow, coeff_norm]
      calc
        _ ≤ |a|^n / (n.factorial : ℝ) * (‖(x : ℂ)^(s-1)‖ * 1) := by
          gcongr
          exact pow_le_one₀ (norm_nonneg _) h1
        _ = _ := by ring
    · filter_upwards with x hx
      exact (hb.mul_left _).summable
    · simp_rw [(hb.mul_left _).tsum_eq]
      exact hi.norm.mul_const _
    · filter_upwards with x hx
      have ht := (NormedSpace.expSeries_div_hasSum_exp (-(I * a) * (1-(x : ℂ)))).mul_left
        ((x : ℂ)^(s-1) * (1-(x : ℂ))^k * exp (I*a))
      convert ht using 1 <;> try rfl
      · funext n
        simp only [F, coeff, pow_add, mul_pow]
        ring
      · rw [← Complex.exp_eq_exp_ℂ, mul_assoc (_ * _) (exp _) _, ← exp_add]
        congr 2
        ring
  convert h using 1
  funext n
  rw [show (∫ x : ℝ in 0..1, F n x) = _ from intervalIntegral.integral_const_mul _ _]
  simp only [betaIntegral, add_sub_cancel_right, cpow_natCast]

theorem OMA.solution : type_of% @OMA.S_mo_453908.main := by
  intro s a k hs
  refine ⟨expansion s a k hs, ?_⟩
  intro ha
  let D := ‖s + (k : ℂ) + 1‖
  let P := ∏ j ∈ range (k+1), ‖s + (j : ℂ)‖
  have hd : 0 < D := lt_of_le_of_lt (abs_nonneg _) ha
  have hr : ‖|a| / D‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) hd.le)]
    exact (div_lt_one hd).mpr ha
  have hg := (hasSum_choose_mul_geometric_of_norm_lt_one k hr).mul_left ((k.factorial : ℝ)/P)
  rw [← mul_one_div]
  apply (series s a k hs).norm_le_of_bounded hg
  intro n
  have hshift (j : ℕ) : D ≤ ‖s + ((k+1+j : ℕ) : ℂ)‖ := by
    dsimp [D]
    rw [Complex.norm_def, Complex.norm_def]
    apply Real.sqrt_le_sqrt
    simp [normSq_apply]
    nlinarith [mul_nonneg (show 0 ≤ (j : ℝ) by positivity) hs.le]
  have hp : D^n ≤ ∏ j ∈ range n, ‖s + ((k+1+j : ℕ) : ℂ)‖ := by
    simpa using (prod_le_prod (s := range n) (f := fun _ => D) (g := fun j => ‖s + ((k+1+j : ℕ) : ℂ)‖)
      (fun _ _ => hd.le) (fun j _ => hshift j))
  have hP : 0 < P := by
    apply prod_pos
    intro i _
    apply norm_pos_iff.mpr
    intro he
    have hz := congrArg Complex.re he
    simp at hz
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hfac : ((n+k).factorial : ℝ) = ((n+k).choose k : ℝ) * n.factorial * k.factorial := by
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial n k).symm
  rw [norm_mul, coeff_norm, betaIntegral_eval_nat_add_one_right hs, norm_div,
    Complex.norm_natCast, norm_prod, show n+k+1 = (k+1)+n by omega, prod_range_add]
  change |a|^n / _ * (_ / (P * _)) ≤ _
  calc
    _ ≤ |a|^n / (n.factorial : ℝ) * (((n+k).factorial : ℝ) / (P * D^n)) := by
      gcongr
    _ = _ := by rw [hfac, div_pow]; field_simp

