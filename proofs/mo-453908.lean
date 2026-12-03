import OMAStatements.S_mo_453908

namespace OMA.X_mo_453908

open Complex Finset MeasureTheory OMA.S_mo_453908

theorem hasSum_exp' (z : ℂ) : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z

theorem norm_le_add (w : ℂ) (hw : 0 ≤ w.re) (t : ℝ) (ht : 0 ≤ t) : ‖w‖ ≤ ‖w + t‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.add_im,
    Complex.ofReal_im, add_zero]
  nlinarith

theorem part1 (s : ℂ) (a : ℝ) (k : ℕ) (hs : 0 < s.re) :
    transform s a k = ∑ j ∈ range (k+1), (-1 : ℂ)^j * k.choose j * scaledLower (s+j) a := by
  have hint : ∀ j : ℕ, IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ (s + j - 1) * Complex.exp (I * a * x)) volume 0 1 := by
    intro j
    refine (intervalIntegral.intervalIntegrable_cpow' ?_).mul_continuousOn (by fun_prop)
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  unfold transform scaledLower
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (fun j _ => (hint j).const_mul _)]
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall fun x hx => ?_
  rw [Set.uIoc_of_le zero_le_one] at hx
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have e1 : (1 - (x : ℂ)) ^ k = ∑ j ∈ range (k+1), (-(x : ℂ)) ^ j * 1 ^ (k - j) * k.choose j := by
    rw [← add_pow]; ring
  rw [e1, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e2 : (x : ℂ) ^ (s + j - 1) = (x : ℂ) ^ (s - 1) * (x : ℂ) ^ j := by
    rw [show s + (j : ℂ) - 1 = (s - 1) + (j : ℂ) by ring, Complex.cpow_add _ _ hx0,
      Complex.cpow_natCast]
  rw [e2, neg_pow, one_pow]
  ring

theorem term (s : ℂ) (hs : 0 < s.re) (a : ℝ) (k n : ℕ) :
    |a| ^ n / (n.factorial : ℝ) * ((k + n).factorial / ∏ j ∈ range (k + n + 1), ‖s + (j : ℂ)‖)
      ≤ (k.factorial : ℝ) / (∏ j ∈ range (k+1), ‖s + (j : ℂ)‖) *
        ((n + k).choose k * (|a| / ‖s + (k : ℂ) + 1‖) ^ n) := by
  have hpos : ∀ j : ℕ, 0 < ‖s + (j : ℂ)‖ := by
    intro j
    apply norm_pos_iff.2
    intro h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  set P := ∏ j ∈ range (k+1), ‖s + (j : ℂ)‖
  set W := ‖s + (k : ℂ) + 1‖
  set Q := ∏ i ∈ range n, ‖s + ((k + 1 + i : ℕ) : ℂ)‖
  have hP : 0 < P := Finset.prod_pos fun j _ => hpos j
  have hW : 0 < W := by
    have := hpos (k + 1)
    simpa [W, add_assoc] using this
  have hsplit : ∏ j ∈ range (k + n + 1), ‖s + (j : ℂ)‖ = P * Q := by
    rw [show k + n + 1 = (k + 1) + n by ring, Finset.prod_range_add]
  have hQ : W ^ n ≤ Q := by
    rw [← Finset.card_range n, ← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => hW.le)
    intro i _
    have h1 := norm_le_add (s + (k : ℂ) + 1) (by simp; linarith) (i : ℝ) (Nat.cast_nonneg i)
    have h2 : s + (k : ℂ) + 1 + ((i : ℝ) : ℂ) = s + ((k + 1 + i : ℕ) : ℂ) := by push_cast; ring
    rw [h2] at h1
    exact h1
  have hQpos : 0 < Q := lt_of_lt_of_le (pow_pos hW n) hQ
  have hfact : ((k + n).factorial : ℝ) = (n + k).choose k * n.factorial * k.factorial := by
    rw [Nat.add_comm k n]; exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial n k).symm
  have hnf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [hsplit, hfact, div_pow]
  have e1 : |a| ^ n / (n.factorial : ℝ) * ((n + k).choose k * n.factorial * k.factorial / (P * Q))
      = (k.factorial : ℝ) / P * ((n + k).choose k * (|a| ^ n / Q)) := by
    field_simp
  rw [e1]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hW n) hQ

theorem part2 (s : ℂ) (a : ℝ) (k : ℕ) (hs : 0 < s.re) (ha : |a| < ‖s + (k : ℂ) + 1‖) :
    ‖transform s a k‖ ≤ (k.factorial : ℝ) / (∏ j ∈ range (k+1), ‖s + (j : ℂ)‖) /
      (1 - |a| / ‖s + (k : ℂ) + 1‖)^(k+1) := by
  set z : ℂ := -I * a with hz
  let c : ℕ → ℂ := fun n => z ^ n / (n.factorial : ℂ)
  let F : ℕ → ℝ → ℂ := fun n x => c n * ((x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (k + n))
  have hcn : ∀ n, ‖c n‖ = |a| ^ n / (n.factorial : ℝ) := by
    intro n
    simp only [c, norm_div, norm_pow, Complex.norm_natCast, hz, norm_neg, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
  -- integrability of each term
  have hFint : ∀ n, Integrable (F n) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro n
    have hv : 0 < (((k + n : ℕ) : ℂ) + 1).re := by simp; positivity
    have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (Complex.betaIntegral_convergent hs hv)
    have h2 : (fun x : ℝ => (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ ((((k + n : ℕ) : ℂ) + 1) - 1))
        = fun x : ℝ => (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (k + n) := by
      funext x; rw [add_sub_cancel_right, Complex.cpow_natCast]
    rw [h2] at h1
    exact h1.const_mul (c n)
  -- the integral of each term is a beta integral
  have hFbeta : ∀ n, ∫ x in Set.Ioc (0 : ℝ) 1, F n x
      = c n * ((k + n).factorial / ∏ j ∈ range (k + n + 1), (s + (j : ℂ))) := by
    intro n
    simp only [F]
    rw [integral_const_mul]
    congr 1
    rw [← Complex.betaIntegral_eval_nat_add_one_right hs (k + n), Complex.betaIntegral,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    rw [add_sub_cancel_right, Complex.cpow_natCast]
  -- summability of the norms of the integrals
  have hM : Integrable (fun x : ℝ => ‖(x : ℂ) ^ (s - 1)‖) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    have : -1 < (s - 1).re := by simp; linarith
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_cpow' this)).norm
  set M := ∫ x in Set.Ioc (0 : ℝ) 1, ‖(x : ℂ) ^ (s - 1)‖
  have hFnorm : ∀ n, ∫ x in Set.Ioc (0 : ℝ) 1, ‖F n x‖ ≤ |a| ^ n / (n.factorial : ℝ) * M := by
    intro n
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
      (hM.const_mul _)
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    simp only [F, norm_mul, norm_pow, hcn]
    have h1 : ‖(1 - (x : ℂ))‖ ≤ 1 := by
      rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have h2 : ‖(1 - (x : ℂ))‖ ^ (k + n) ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
    have h3 : 0 ≤ |a| ^ n / (n.factorial : ℝ) := by positivity
    calc |a| ^ n / (n.factorial : ℝ) * (‖(x : ℂ) ^ (s - 1)‖ * ‖(1 - (x : ℂ))‖ ^ (k + n))
        ≤ |a| ^ n / (n.factorial : ℝ) * (‖(x : ℂ) ^ (s - 1)‖ * 1) := by
          apply mul_le_mul_of_nonneg_left _ h3
          exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = |a| ^ n / (n.factorial : ℝ) * ‖(x : ℂ) ^ (s - 1)‖ := by ring
  have hsum : Summable fun n => ∫ x in Set.Ioc (0 : ℝ) 1, ‖F n x‖ :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) hFnorm
      ((Real.summable_pow_div_factorial |a|).mul_right M)
  -- the series representation
  have hG : ∀ x : ℝ, (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ k * Complex.exp (I * a * x)
      = Complex.exp (I * a) * ∑' n, F n x := by
    intro x
    have e1 : Complex.exp (I * a * x) = Complex.exp (I * a) * Complex.exp (z * (1 - x)) := by
      rw [← Complex.exp_add, hz]; congr 1; ring
    have e2 : Complex.exp (z * (1 - x)) = ∑' n, (z * (1 - x)) ^ n / (n.factorial : ℂ) :=
      (hasSum_exp' _).tsum_eq.symm
    have e3 : ∑' n, F n x = (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ k *
        ∑' n, (z * (1 - x)) ^ n / (n.factorial : ℂ) := by
      rw [← tsum_mul_left]
      congr 1
      funext n
      rw [mul_pow z (1 - (x : ℂ)) n]
      simp only [F, c]
      rw [pow_add]
      ring
    rw [e1, e2, e3]
    ring
  have htr : transform s a k = Complex.exp (I * a) *
      ∑' n, c n * ((k + n).factorial / ∏ j ∈ range (k + n + 1), (s + (j : ℂ))) := by
    unfold transform
    rw [intervalIntegral.integral_of_le zero_le_one]
    simp_rw [hG]
    rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hFint hsum]
    simp_rw [hFbeta]
  -- the bound
  set r := |a| / ‖s + (k : ℂ) + 1‖
  have hW : 0 < ‖s + (k : ℂ) + 1‖ := lt_of_le_of_lt (abs_nonneg a) ha
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one hW).2 ha
  set K0 := (k.factorial : ℝ) / (∏ j ∈ range (k+1), ‖s + (j : ℂ)‖)
  have hbnd : ∀ n, ‖c n * ((k + n).factorial / ∏ j ∈ range (k + n + 1), (s + (j : ℂ)))‖
      ≤ K0 * ((n + k).choose k * r ^ n) := by
    intro n
    rw [norm_mul, hcn, norm_div, norm_prod, Complex.norm_natCast]
    exact term s hs a k n
  have hgeo : Summable fun n : ℕ => K0 * (((n + k).choose k : ℝ) * r ^ n) :=
    (summable_choose_mul_geometric_of_norm_lt_one k (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)).mul_left K0
  have hnsum := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbnd hgeo
  rw [htr, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc ‖∑' n, c n * ((k + n).factorial / ∏ j ∈ range (k + n + 1), (s + (j : ℂ)))‖
      ≤ ∑' n, ‖c n * ((k + n).factorial / ∏ j ∈ range (k + n + 1), (s + (j : ℂ)))‖ :=
        norm_tsum_le_tsum_norm hnsum
    _ ≤ ∑' n : ℕ, K0 * (((n + k).choose k : ℝ) * r ^ n) := hnsum.tsum_le_tsum hbnd hgeo
    _ = K0 * (1 / (1 - r) ^ (k + 1)) := by
        rw [tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one k
          (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)]
    _ = _ := by rw [mul_one_div]

theorem X_main : ∀ (s : ℂ) (a : ℝ) (k : ℕ), 0 < s.re →
  transform s a k = ∑ j ∈ range (k+1), (-1 : ℂ)^j * k.choose j * scaledLower (s+j) a ∧
  (|a| < ‖s + (k : ℂ) + 1‖ →
    ‖transform s a k‖ ≤ (k.factorial : ℝ) / (∏ j ∈ range (k+1), ‖s + (j : ℂ)‖) /
      (1 - |a| / ‖s + (k : ℂ) + 1‖)^(k+1)) :=
  fun s a k hs => ⟨part1 s a k hs, part2 s a k hs⟩

end OMA.X_mo_453908

theorem OMA.solution : type_of% @OMA.S_mo_453908.main := OMA.X_mo_453908.X_main
