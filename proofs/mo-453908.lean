import OMAStatements.S_mo_453908
import Mathlib

namespace OMA.P453908

theorem sjne (s : ℂ) (hs : 0 < s.re) (t : ℝ) (ht : 0 ≤ t) : s + (t : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

theorem gamma_prod (s : ℂ) (hs : 0 < s.re) (n : ℕ) :
    Complex.Gamma (s + ((n : ℂ) + 1)) = Complex.Gamma s * ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Finset.prod_range_one, add_zero]
    rw [Complex.Gamma_add_one s (by simpa using sjne s hs 0 le_rfl), mul_comm]
  | succ n ih =>
    have hne : s + ((n : ℂ) + 1) ≠ 0 := by
      have := sjne s hs ((n : ℝ) + 1) (by positivity)
      push_cast at this
      exact this
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih,
      show s + (((n + 1 : ℕ) : ℂ) + 1) = (s + ((n : ℂ) + 1)) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ hne]
    push_cast
    ring

theorem beta_nat (s : ℂ) (hs : 0 < s.re) (n : ℕ) :
    (∫ x : ℝ in 0..1, (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ n) =
      (n.factorial : ℂ) / ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral hs (t := (n : ℂ) + 1)
    (by simp; positivity)
  simp only [Complex.betaIntegral, add_sub_cancel_right, Complex.cpow_natCast] at h
  rw [Complex.Gamma_nat_eq_factorial, gamma_prod s hs n] at h
  have hP : ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    have := sjne s hs (j : ℝ) (by positivity)
    simpa using this
  rw [eq_div_iff hP]
  apply mul_left_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hs)
  linear_combination (-1 : ℂ) * h

theorem part1 (s : ℂ) (a : ℝ) (k : ℕ) (hs : 0 < s.re) :
    OMA.S_mo_453908.transform s a k = ∑ j ∈ Finset.range (k+1),
      (-1 : ℂ)^j * k.choose j * OMA.S_mo_453908.scaledLower (s+j) a := by
  have hint : ∀ j ∈ Finset.range (k+1), IntervalIntegrable (fun x : ℝ => (-1 : ℂ)^j * k.choose j *
      ((x : ℂ) ^ (s + j - 1) * Complex.exp (Complex.I * a * x))) MeasureTheory.volume 0 1 := by
    intro j _
    refine IntervalIntegrable.const_mul ?_ _
    refine (intervalIntegral.intervalIntegrable_cpow' ?_).mul_continuousOn
      (Continuous.continuousOn (by fun_prop))
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    simp
    linarith
  have hexp : ∀ y : ℂ, (1 - y) ^ k = ∑ j ∈ Finset.range (k+1), (-1 : ℂ)^j * k.choose j * y ^ j := by
    intro y
    rw [show 1 - y = -y + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_pow]
    ring
  calc OMA.S_mo_453908.transform s a k
      = ∫ x : ℝ in 0..1, ∑ j ∈ Finset.range (k+1), (-1 : ℂ)^j * k.choose j *
          ((x : ℂ) ^ (s + j - 1) * Complex.exp (Complex.I * a * x)) := by
        rw [OMA.S_mo_453908.transform]
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
        rw [Set.uIoc_of_le zero_le_one] at hx
        have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
        rw [hexp, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show s + (j : ℂ) - 1 = (s - 1) + (j : ℂ) by ring, Complex.cpow_add _ _ hx0,
          Complex.cpow_natCast]
        ring
    _ = ∑ j ∈ Finset.range (k+1), ∫ x : ℝ in 0..1, (-1 : ℂ)^j * k.choose j *
          ((x : ℂ) ^ (s + j - 1) * Complex.exp (Complex.I * a * x)) :=
        intervalIntegral.integral_finset_sum hint
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul, OMA.S_mo_453908.scaledLower]

theorem norm_mono (s : ℂ) (hs : 0 < s.re) (t t' : ℝ) (h0 : 0 ≤ t') (h1 : t' ≤ t) :
    ‖s + (t' : ℂ)‖ ≤ ‖s + (t : ℂ)‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith

theorem prod_ge (s : ℂ) (hs : 0 < s.re) (k m : ℕ) :
    (∏ j ∈ Finset.range (k+1), ‖s + (j : ℂ)‖) * ‖s + (k : ℂ) + 1‖ ^ m ≤
      ∏ j ∈ Finset.range (k + m + 1), ‖s + (j : ℂ)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, show k + (m + 1) + 1 = (k + m + 1) + 1 by ring,
      Finset.prod_range_succ _ (k + m + 1)]
    apply mul_le_mul ih _ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have := norm_mono s hs ((k + m + 1 : ℕ) : ℝ) ((k : ℝ) + 1) (by positivity)
      (by push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
    push_cast at this ⊢
    rw [add_assoc]
    exact this


theorem int_F (s : ℂ) (a : ℝ) (k m : ℕ) (hs : 0 < s.re) :
    (∫ x : ℝ in 0..1, (x : ℂ) ^ (s - 1) * ((1 - (x : ℂ)) ^ k *
        ((-(Complex.I * a * (1 - (x : ℂ)))) ^ m / (m.factorial : ℂ)))) =
      ((-(Complex.I * a)) ^ m / (m.factorial : ℂ)) *
        (((k + m).factorial : ℂ) / ∏ j ∈ Finset.range (k + m + 1), (s + (j : ℂ))) := by
  rw [← beta_nat s hs (k + m), ← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  rw [show -(Complex.I * a * (1 - (x : ℂ))) = (-(Complex.I * a)) * (1 - (x : ℂ)) by ring,
    mul_pow, pow_add]
  ring

theorem norm_int_F (s : ℂ) (a : ℝ) (k m : ℕ) (hs : 0 < s.re) :
    ‖((-(Complex.I * a)) ^ m / (m.factorial : ℂ)) *
        (((k + m).factorial : ℂ) / ∏ j ∈ Finset.range (k + m + 1), (s + (j : ℂ)))‖ ≤
      (k.factorial : ℝ) / (∏ j ∈ Finset.range (k+1), ‖s + (j : ℂ)‖) *
        (((m + k).choose k : ℝ) * (|a| / ‖s + (k : ℂ) + 1‖) ^ m) := by
  have hQ : 0 < ∏ j ∈ Finset.range (k+1), ‖s + (j : ℂ)‖ := by
    refine Finset.prod_pos fun j _ => norm_pos_iff.mpr ?_
    simpa using sjne s hs (j : ℝ) (by positivity)
  have hN : 0 < ‖s + (k : ℂ) + 1‖ := by
    refine norm_pos_iff.mpr ?_
    have := sjne s hs ((k : ℝ) + 1) (by positivity)
    push_cast at this
    rwa [add_assoc]
  have hP := prod_ge s hs k m
  have hfact : ((m + k).choose k : ℝ) * (m.factorial : ℝ) * (k.factorial : ℝ) =
      ((k + m).factorial : ℝ) := by
    rw [add_comm k m]; exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m k
  have hmf : (0 : ℝ) < m.factorial := by positivity
  have hL : ‖((-(Complex.I * a)) ^ m / (m.factorial : ℂ)) *
        (((k + m).factorial : ℂ) / ∏ j ∈ Finset.range (k + m + 1), (s + (j : ℂ)))‖ =
      (|a| ^ m * ((m + k).choose k : ℝ) * k.factorial) /
        ∏ j ∈ Finset.range (k + m + 1), ‖s + (j : ℂ)‖ := by
    rw [norm_mul, norm_div, norm_div, norm_prod, norm_pow, norm_neg, norm_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, Complex.norm_natCast, ← hfact]
    field_simp
  have hR : (k.factorial : ℝ) / (∏ j ∈ Finset.range (k+1), ‖s + (j : ℂ)‖) *
        (((m + k).choose k : ℝ) * (|a| / ‖s + (k : ℂ) + 1‖) ^ m) =
      (|a| ^ m * ((m + k).choose k : ℝ) * k.factorial) /
        ((∏ j ∈ Finset.range (k+1), ‖s + (j : ℂ)‖) * ‖s + (k : ℂ) + 1‖ ^ m) := by
    rw [div_pow]
    field_simp
  rw [hL, hR]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hP

theorem part2 (s : ℂ) (a : ℝ) (k : ℕ) (hs : 0 < s.re) (ha : |a| < ‖s + (k : ℂ) + 1‖) :
    ‖OMA.S_mo_453908.transform s a k‖ ≤ (k.factorial : ℝ) /
      (∏ j ∈ Finset.range (k+1), ‖s + (j : ℂ)‖) / (1 - |a| / ‖s + (k : ℂ) + 1‖)^(k+1) := by
  set F : ℕ → ℝ → ℂ := fun m x => (x : ℂ) ^ (s - 1) * ((1 - (x : ℂ)) ^ k *
        ((-(Complex.I * a * (1 - (x : ℂ)))) ^ m / (m.factorial : ℂ))) with hFdef
  set f : ℝ → ℂ := fun x => (x : ℂ) ^ (s - 1) * ((1 - (x : ℂ)) ^ k *
        Complex.exp (-(Complex.I * a * (1 - (x : ℂ))))) with hfdef
  have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1)) MeasureTheory.volume 0 1 :=
    intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)
  have hT : OMA.S_mo_453908.transform s a k = Complex.exp (Complex.I * a) * ∫ x : ℝ in 0..1, f x := by
    rw [OMA.S_mo_453908.transform, ← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    simp only [hfdef]
    rw [show Complex.I * a * x = Complex.I * a + -(Complex.I * a * (1 - (x : ℂ))) by ring,
      Complex.exp_add]
    ring
  have hFi : ∀ m, IntervalIntegrable (F m) MeasureTheory.volume 0 1 := fun m =>
    hint.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume)
    (a := 0) (b := 1) (F := F) (f := f)
    (fun m t => t ^ (s.re - 1) * (|a| ^ m / (m.factorial : ℝ)))
    (fun m => (intervalIntegrable_iff.mp (hFi m)).aestronglyMeasurable)
    (fun m => Filter.Eventually.of_forall fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have h1t : ‖(1 : ℂ) - (t : ℂ)‖ ≤ 1 := by
        rw [show (1 : ℂ) - t = ((1 - t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
        linarith [ht.1]
      simp only [hFdef]
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_neg, norm_mul, norm_mul,
        Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re, Complex.one_re]
      have hb1 : ‖(1 : ℂ) - (t : ℂ)‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) h1t
      have hb2 : (1 * |a| * ‖(1 : ℂ) - (t : ℂ)‖) ^ m ≤ |a| ^ m :=
        pow_le_pow_left₀ (by positivity)
          (by rw [one_mul]; exact mul_le_of_le_one_right (abs_nonneg a) h1t) m
      calc t ^ (s.re - 1) * (‖(1 : ℂ) - (t : ℂ)‖ ^ k *
            ((1 * |a| * ‖(1 : ℂ) - (t : ℂ)‖) ^ m / (m.factorial : ℝ)))
          ≤ t ^ (s.re - 1) * (1 * (|a| ^ m / (m.factorial : ℝ))) := by
            have : 0 ≤ t ^ (s.re - 1) := Real.rpow_nonneg ht.1.le _
            gcongr
        _ = _ := by ring)
    (Filter.Eventually.of_forall fun t _ => (Real.summable_pow_div_factorial |a|).mul_left _)
    (by
      simp_rw [tsum_mul_left]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const _)
    (Filter.Eventually.of_forall fun t _ => by
      have h := NormedSpace.expSeries_div_hasSum_exp (-(Complex.I * a * (1 - (t : ℂ))))
      rw [← Complex.exp_eq_exp_ℂ] at h
      exact (h.mul_left ((1 - (t : ℂ)) ^ k)).mul_left ((t : ℂ) ^ (s - 1)))
  have hN : 0 < ‖s + (k : ℂ) + 1‖ := lt_of_le_of_lt (abs_nonneg a) ha
  have hr : ‖|a| / ‖s + (k : ℂ) + 1‖‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_one hN]
    exact ha
  have hg := (hasSum_choose_mul_geometric_of_norm_lt_one k hr).mul_left
    ((k.factorial : ℝ) / (∏ j ∈ Finset.range (k+1), ‖s + (j : ℂ)‖))
  have hb := hsum.norm_le_of_bounded hg (fun m => by
    simp only [hFdef]
    rw [int_F s a k m hs]
    exact norm_int_F s a k m hs)
  rw [hT, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [div_eq_mul_one_div _ ((1 - |a| / ‖s + (k : ℂ) + 1‖) ^ (k + 1))]
  exact hb

end OMA.P453908

theorem OMA.solution : type_of% @OMA.S_mo_453908.main := by
  intro s a k hs
  exact ⟨OMA.P453908.part1 s a k hs, OMA.P453908.part2 s a k hs⟩

