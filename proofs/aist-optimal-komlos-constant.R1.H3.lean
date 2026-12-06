import OMAReductions.R_aist_optimal_komlos_constant_R1

-- Step aist-optimal-komlos-constant.R1.H3: hypothesis H3 of reduction aist-optimal-komlos-constant.R1
-- Credit: @crapimge
-- H3 := (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6, (6 - t) * (4 / Real.sqrt (2 * Real.pi) *     ∫ s in (0 : ℝ)..(Real.pi * t / (2 * (690129 / 100000))), Real.exp (-(s ^ 2) / 2)) ≤ 1

namespace OMA

open MeasureTheory intervalIntegral

noncomputable section

/-- `k = π / (2 * 6.90129) = π * 50000 / 690129`. -/
private def kv : ℝ := Real.pi * 50000 / 690129

private def rr : ℝ := 0.000000013588

/-- Coefficient of `a ^ (2m+1)` after integrating the truncated exponential Taylor series. -/
private def alp (m : ℕ) : ℝ :=
  (-1:ℝ)^m / (2^m * (m.factorial:ℝ) * (2*(m:ℝ)+1))

/-- Coefficient of `kv ^ (2m+1)` after the outer integration. -/
private def coef (m : ℕ) : ℝ :=
  alp m * ((6:ℝ)^(2*m+3) / ((2*(m:ℝ)+2) * (2*(m:ℝ)+3)))

set_option maxHeartbeats 2000000 in
private lemma kv_nonneg : 0 ≤ kv := by unfold kv; positivity

set_option maxHeartbeats 2000000 in
private lemma kv_upper : kv ≤ 0.2276090885609642 := by
  have h := Real.pi_lt_d20
  unfold kv
  nlinarith

set_option maxHeartbeats 2000000 in
private lemma kv_lower : (0.2276090885609641 : ℝ) ≤ kv := by
  have h := Real.pi_gt_d20
  unfold kv
  nlinarith

set_option maxHeartbeats 2000000 in
private lemma rr_pos : (0:ℝ) < rr := by unfold rr; norm_num

set_option maxHeartbeats 2000000 in
/-- 11-term Taylor bound for `exp (-y)` on `[0,1]`. -/
private lemma exp_neg_taylor {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp (-y) ≤ (∑ m ∈ Finset.range 11, (-y) ^ m / (m.factorial : ℝ)) +
      y ^ 11 * (((11:ℕ).succ : ℝ) / ((Nat.factorial 11 : ℝ) * ((11:ℕ):ℝ))) := by
  have habs : |-y| ≤ 1 := by rw [abs_neg, abs_of_nonneg hy0]; exact hy1
  have h := Real.exp_bound (x := -y) (n := 11) habs (by norm_num)
  rw [abs_neg, abs_of_nonneg hy0] at h
  have h1 := (abs_sub_le_iff.1 h).1
  linarith

set_option maxHeartbeats 2000000 in
private lemma taylor_mono (m : ℕ) {s : ℝ} :
    (-(s^2/2))^m / (m.factorial:ℝ) = ((-1:ℝ)^m / (2^m * (m.factorial:ℝ))) * (s^2)^m := by
  rw [neg_pow, div_pow]
  have h2 : ((2:ℝ)^m) ≠ 0 := by positivity
  have h3 : (m.factorial:ℝ) ≠ 0 := by positivity
  field_simp

set_option maxHeartbeats 2000000 in
private lemma integral_taylor (a : ℝ) :
    ∫ s in (0:ℝ)..a, (∑ m ∈ Finset.range 11, (-(s^2/2))^m / (m.factorial:ℝ))
      = ∑ m ∈ Finset.range 11, alp m * a^(2*m+1) := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro m hm
    show ∫ s in (0:ℝ)..a, (-(s^2/2))^m / (m.factorial:ℝ) = alp m * a^(2*m+1)
    simp_rw [taylor_mono m]
    simp only [← pow_mul]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have h0 : (0:ℝ)^(2*m+1) = 0 := by apply zero_pow; omega
    rw [h0, sub_zero]
    push_cast
    unfold alp
    field_simp
  · intro m hm
    exact Continuous.intervalIntegrable (by fun_prop : Continuous fun s : ℝ => (-(s^2/2))^m / (m.factorial:ℝ)) 0 a

set_option maxHeartbeats 2000000 in
/-- The inner integral is bounded by the integrated Taylor polynomial plus `a * rr`. -/
private lemma inner_bound (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1.37) :
    ∫ s in (0:ℝ)..a, Real.exp (-(s^2/2)) ≤
      (∑ m ∈ Finset.range 11, alp m * a^(2*m+1)) + a * rr := by
  have hc : (0:ℝ) ≤ (((11:ℕ).succ : ℝ) / ((Nat.factorial 11 : ℝ) * ((11:ℕ):ℝ))) := by norm_num
  have hpt : ∀ s ∈ Set.Icc (0:ℝ) a, Real.exp (-(s^2/2)) ≤
      (∑ m ∈ Finset.range 11, (-(s^2/2))^m / (m.factorial:ℝ)) + rr := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1.37 := le_trans hs.2 ha1
    have hy0 : 0 ≤ s^2/2 := by positivity
    have hy1 : s^2/2 ≤ 1 := by nlinarith
    have h := exp_neg_taylor hy0 hy1
    have hrem : (s^2/2)^11 * (((11:ℕ).succ : ℝ) / ((Nat.factorial 11 : ℝ) * ((11:ℕ):ℝ))) ≤ rr := by
      have hs2 : s^2/2 ≤ 0.93845 := by nlinarith
      have hp : (s^2/2)^11 ≤ (0.93845:ℝ)^11 := pow_le_pow_left₀ hy0 hs2 11
      have hmul := mul_le_mul_of_nonneg_right hp hc
      have hnum : (0.93845:ℝ)^11 * (((11:ℕ).succ : ℝ) / ((Nat.factorial 11 : ℝ) * ((11:ℕ):ℝ))) ≤ rr := by
        unfold rr
        norm_num
      linarith
    exact le_trans h (add_le_add_right hrem _)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := a) ha0
    (Continuous.intervalIntegrable (by fun_prop : Continuous fun s : ℝ => Real.exp (-(s^2/2))) 0 a)
    (Continuous.intervalIntegrable (by fun_prop : Continuous fun s : ℝ => (∑ m ∈ Finset.range 11, (-(s^2/2))^m / (m.factorial:ℝ)) + rr) 0 a)
    hpt
  have hint : ∫ s in (0:ℝ)..a, ((∑ m ∈ Finset.range 11, (-(s^2/2))^m / (m.factorial:ℝ)) + rr)
      = (∑ m ∈ Finset.range 11, alp m * a^(2*m+1)) + a * rr := by
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun s : ℝ => (∑ m ∈ Finset.range 11, (-(s^2/2))^m / (m.factorial:ℝ))) 0 a)
      intervalIntegrable_const]
    rw [integral_taylor]
    congr 1
    rw [intervalIntegral.integral_const]
    ring
  linarith [hmono, hint]

set_option maxHeartbeats 2000000 in
/-- Evaluation of `∫₀⁶ (6-t) t^n`. -/
private lemma outer_term (n : ℕ) :
    ∫ t in (0:ℝ)..6, (6-t) * t^n = (6:ℝ)^(n+2)/(((n:ℝ)+1)*((n:ℝ)+2)) := by
  have h1 : ∫ t in (0:ℝ)..6, (6-t) * t^n = ∫ t in (0:ℝ)..6, (6*t^n - t^(n+1)) := by
    apply integral_congr
    intro t ht
    ring
  rw [h1, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop : Continuous fun t : ℝ => 6*t^n) 0 6)
    (Continuous.intervalIntegrable (by fun_prop : Continuous fun t : ℝ => t^(n+1)) 0 6),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  have e1 : (0:ℝ)^(n+1) = 0 := by apply zero_pow; omega
  have e2 : (0:ℝ)^(n+1+1) = 0 := by apply zero_pow; omega
  have e3 : (6:ℝ)^(n+1+1) = 6^(n+2) := by
    rw [show n+1+1 = n+2 from by omega]
  rw [e1, e2, sub_zero, sub_zero, e3]
  rw [show ((n+1:ℕ) : ℝ) + 1 = (n:ℝ) + 2 from by push_cast; ring]
  have e5 : (6:ℝ)^(n+2) = 6^(n+1) * 6 := by
    rw [show n+2 = (n+1)+1 from by omega, pow_succ]
  rw [e5]
  have h1' : ((n:ℝ)+1) ≠ 0 := by positivity
  have h2' : ((n:ℝ)+2) ≠ 0 := by positivity
  field_simp
  ring

set_option maxHeartbeats 2000000 in
/-- The outer integral of the polynomial bound, evaluated exactly. -/
private lemma compute_outer :
    ∫ t in (0:ℝ)..6, (6 - t) * ((∑ m ∈ Finset.range 11, alp m * (kv * t)^(2*m+1)) + (kv * t) * rr)
      = (∑ m ∈ Finset.range 11, coef m * kv^(2*m+1)) + 36 * kv * rr := by
  have hsplit : ∀ t : ℝ, (6 - t) * ((∑ m ∈ Finset.range 11, alp m * (kv * t)^(2*m+1)) + (kv * t) * rr)
      = ∑ m ∈ Finset.range 11, (alp m * kv^(2*m+1)) * ((6 - t) * t^(2*m+1)) + (kv * rr) * ((6 - t) * t) := by
    intro t
    rw [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro m hm
      rw [mul_pow]
      ring
    · ring
  simp only [hsplit]
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop : Continuous fun t : ℝ => (∑ m ∈ Finset.range 11, (alp m * kv^(2*m+1)) * ((6 - t) * t^(2*m+1)))) 0 6)
    (Continuous.intervalIntegrable (by fun_prop : Continuous fun t : ℝ => (kv * rr) * ((6 - t) * t)) 0 6)]
  congr 1
  · rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl ?_
      intro m hm
      rw [intervalIntegral.integral_const_mul, outer_term (2*m+1)]
      have hd1 : ((((2*m+1:ℕ)):ℝ)+1) = ((2:ℝ)*(m:ℝ)+2) := by push_cast; ring
      have hd2 : ((((2*m+1:ℕ)):ℝ)+2) = ((2:ℝ)*(m:ℝ)+3) := by push_cast; ring
      have he : (2*m+1)+2 = 2*m+3 := by omega
      rw [he, hd1, hd2]
      unfold coef
      ring
    · intro m hm
      exact Continuous.intervalIntegrable (by fun_prop : Continuous fun t : ℝ => (alp m * kv^(2*m+1)) * ((6 - t) * t^(2*m+1))) 0 6
  · rw [intervalIntegral.integral_const_mul]
    have h := outer_term 1
    simp only [pow_one] at h
    rw [h]
    norm_num
    ring


set_option maxHeartbeats 2000000 in
/-- The numeric bound on `∑ coef m * kv^(2m+1) + 36 * kv * rr`. -/
private lemma numeric :
    (∑ m ∈ Finset.range 11, coef m * kv^(2*m+1)) + 36 * kv * rr ≤ 7.519855032 := by
  have h0 : (36:ℝ) * kv ≤ 8.1939271882 := by
    have h : (36:ℝ) * kv ≤ 36 * (0.2276090885609642:ℝ) := by nlinarith [kv_upper]
    have h2 : (36:ℝ) * (0.2276090885609642:ℝ) ≤ 8.1939271882 := by norm_num
    linarith
  have h1 : ((-324/5:ℝ)) * kv^3 ≤ -0.7640887491 := by
    have hp : (0.2276090885609641:ℝ)^3 ≤ kv^3 := pow_le_pow_left₀ (by norm_num) kv_lower 3
    have hmul := mul_le_mul_of_nonpos_left hp (by norm_num : ((-324/5:ℝ)) ≤ 0)
    have hnum : ((-324/5:ℝ)) * (0.2276090885609641:ℝ)^3 ≤ -0.7640887491 := by norm_num
    linarith
  have h2 : ((5832/35:ℝ)) * kv^5 ≤ 0.1017882082 := by
    have hp : kv^5 ≤ (0.2276090885609642:ℝ)^5 := pow_le_pow_left₀ kv_nonneg kv_upper 5
    have hmul := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ (5832/35:ℝ))
    have hnum : ((5832/35:ℝ)) * (0.2276090885609642:ℝ)^5 ≤ 0.1017882082 := by norm_num
    linarith
  have h3 : ((-2916/7:ℝ)) * kv^7 ≤ -0.0131830736 := by
    have hp : (0.2276090885609641:ℝ)^7 ≤ kv^7 := pow_le_pow_left₀ (by norm_num) kv_lower 7
    have hmul := mul_le_mul_of_nonpos_left hp (by norm_num : ((-2916/7:ℝ)) ≤ 0)
    have hnum : ((-2916/7:ℝ)) * (0.2276090885609641:ℝ)^7 ≤ -0.0131830736 := by norm_num
    linarith
  have h4 : ((52488/55:ℝ)) * kv^9 ≤ 0.0015646015 := by
    have hp : kv^9 ≤ (0.2276090885609642:ℝ)^9 := pow_le_pow_left₀ kv_nonneg kv_upper 9
    have hmul := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ (52488/55:ℝ))
    have hnum : ((52488/55:ℝ)) * (0.2276090885609642:ℝ)^9 ≤ 0.0015646015 := by norm_num
    linarith
  have h5 : ((-1417176/715:ℝ)) * kv^11 ≤ -0.0001683462 := by
    have hp : (0.2276090885609641:ℝ)^11 ≤ kv^11 := pow_le_pow_left₀ (by norm_num) kv_lower 11
    have hmul := mul_le_mul_of_nonpos_left hp (by norm_num : ((-1417176/715:ℝ)) ≤ 0)
    have hnum : ((-1417176/715:ℝ)) * (0.2276090885609641:ℝ)^11 ≤ -0.0001683462 := by norm_num
    linarith
  have h6 : ((8503056/2275:ℝ)) * kv^13 ≤ 0.00001644593 := by
    have hp : kv^13 ≤ (0.2276090885609642:ℝ)^13 := pow_le_pow_left₀ kv_nonneg kv_upper 13
    have hmul := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ (8503056/2275:ℝ))
    have hnum : ((8503056/2275:ℝ)) * (0.2276090885609642:ℝ)^13 ≤ 0.00001644593 := by norm_num
    linarith
  have h7 : ((-19131876/2975:ℝ)) * kv^15 ≤ -0.00000146593 := by
    have hp : (0.2276090885609641:ℝ)^15 ≤ kv^15 := pow_le_pow_left₀ (by norm_num) kv_lower 15
    have hmul := mul_le_mul_of_nonpos_left hp (by norm_num : ((-19131876/2975:ℝ)) ≤ 0)
    have hnum : ((-19131876/2975:ℝ)) * (0.2276090885609641:ℝ)^15 ≤ -0.00000146593 := by norm_num
    linarith
  have h8 : ((114791256/11305:ℝ)) * kv^17 ≤ 0.00000012 := by
    have hp : kv^17 ≤ (0.2276090885609642:ℝ)^17 := pow_le_pow_left₀ kv_nonneg kv_upper 17
    have hmul := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ (114791256/11305:ℝ))
    have hnum : ((114791256/11305:ℝ)) * (0.2276090885609642:ℝ)^17 ≤ 0.00000012 := by norm_num
    linarith
  have h9 : ((-344373768/23275:ℝ)) * kv^19 ≤ -0.00000000905 := by
    have hp : (0.2276090885609641:ℝ)^19 ≤ kv^19 := pow_le_pow_left₀ (by norm_num) kv_lower 19
    have hmul := mul_le_mul_of_nonpos_left hp (by norm_num : ((-344373768/23275:ℝ)) ≤ 0)
    have hnum : ((-344373768/23275:ℝ)) * (0.2276090885609641:ℝ)^19 ≤ -0.00000000905 := by norm_num
    linarith
  have h10 : ((6198727824/309925:ℝ)) * kv^21 ≤ 0.00000000064 := by
    have hp : kv^21 ≤ (0.2276090885609642:ℝ)^21 := pow_le_pow_left₀ kv_nonneg kv_upper 21
    have hmul := mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ (6198727824/309925:ℝ))
    have hnum : ((6198727824/309925:ℝ)) * (0.2276090885609642:ℝ)^21 ≤ 0.00000000064 := by norm_num
    linarith
  have hr : 36 * kv * rr ≤ 0.0000001114 := by
    have hp : (36:ℝ) * kv ≤ 36 * (0.2276090885609642:ℝ) := by nlinarith [kv_upper]
    have hmul := mul_le_mul_of_nonneg_right hp (le_of_lt rr_pos)
    have hnum : (36:ℝ) * (0.2276090885609642:ℝ) * rr ≤ 0.0000001114 := by unfold rr; norm_num
    linarith
  simp only [Finset.sum_range_succ, coef, alp, pow_one]
  norm_num
  linarith [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hr]

set_option maxHeartbeats 2000000 in
/-- The outer integral bound. -/
private lemma outer_integral :
    ∫ t in (0:ℝ)..6, (6 - t) * (∫ s in (0:ℝ)..(kv * t), Real.exp (-(s^2/2))) ≤ 7.519855032 := by
  have hpt : ∀ t ∈ Set.Icc (0:ℝ) 6,
      (6 - t) * (∫ s in (0:ℝ)..(kv * t), Real.exp (-(s^2/2)))
      ≤ (6 - t) * ((∑ m ∈ Finset.range 11, alp m * (kv * t)^(2*m+1)) + (kv * t) * rr) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht6 : t ≤ 6 := ht.2
    have h6 : 0 ≤ 6 - t := by linarith
    have ha0 : 0 ≤ kv * t := mul_nonneg kv_nonneg ht0
    have ha1 : kv * t ≤ 1.37 := by nlinarith [kv_upper]
    exact mul_le_mul_of_nonneg_left (inner_bound (kv*t) ha0 ha1) h6
  have hcont : Continuous fun t : ℝ => ∫ s in (0:ℝ)..(kv * t), Real.exp (-(s^2/2)) := by
    have hprim : Continuous fun a : ℝ => ∫ s in (0:ℝ)..a, Real.exp (-(s^2/2)) :=
      continuous_primitive (fun a b => Continuous.intervalIntegrable (by fun_prop : Continuous fun s : ℝ => Real.exp (-(s^2/2))) a b) 0
    exact hprim.comp (by fun_prop : Continuous fun t : ℝ => kv * t)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 6) (by norm_num)
    (f := fun t : ℝ => (6 - t) * (∫ s in (0:ℝ)..(kv * t), Real.exp (-(s^2/2))))
    (g := fun t : ℝ => (6 - t) * ((∑ m ∈ Finset.range 11, alp m * (kv * t)^(2*m+1)) + (kv * t) * rr))
    (Continuous.intervalIntegrable ((continuous_const.sub continuous_id).mul hcont) 0 6)
    (Continuous.intervalIntegrable (by fun_prop : Continuous fun t : ℝ => (6 - t) * ((∑ m ∈ Finset.range 11, alp m * (kv * t)^(2*m+1)) + (kv * t) * rr)) 0 6)
    hpt
  have hmono' : (∫ t in (0:ℝ)..6, (6 - t) * (∫ s in (0:ℝ)..(kv * t), Real.exp (-(s^2/2))))
      ≤ ∫ t in (0:ℝ)..6, (6 - t) * ((∑ m ∈ Finset.range 11, alp m * (kv * t)^(2*m+1)) + (kv * t) * rr) := hmono
  have hval := compute_outer
  have hnum := numeric
  linarith [hmono', hval.le, hnum]


end

end OMA

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_aist_optimal_komlos_constant_R1.H3 := by
  change (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6, (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
    ∫ s in (0 : ℝ)..(Real.pi * t / (2 * (690129 / 100000))), Real.exp (-(s ^ 2) / 2)) ≤ 1
  have harg : ∀ t : ℝ, Real.pi * t / (2 * (690129 / 100000)) = kv * t := by
    intro t
    unfold kv
    field_simp
    ring
  have hstep : (∫ t in (0 : ℝ)..6, (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
      ∫ s in (0 : ℝ)..(Real.pi * t / (2 * (690129 / 100000))), Real.exp (-(s ^ 2) / 2)))
      = (4 / Real.sqrt (2 * Real.pi)) *
        ∫ t in (0:ℝ)..6, (6 - t) * (∫ s in (0:ℝ)..(kv * t), Real.exp (-(s^2/2))) := by
    have h1 : (∫ t in (0 : ℝ)..6, (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
        ∫ s in (0 : ℝ)..(Real.pi * t / (2 * (690129 / 100000))), Real.exp (-(s ^ 2) / 2)))
        = ∫ t in (0:ℝ)..6, (4 / Real.sqrt (2*Real.pi)) *
          ((6 - t) * (∫ s in (0:ℝ)..(kv * t), Real.exp (-(s^2/2)))) := by
      apply intervalIntegral.integral_congr
      intro t ht
      show (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
          ∫ s in (0 : ℝ)..(Real.pi * t / (2 * (690129 / 100000))), Real.exp (-(s ^ 2) / 2))
        = (4 / Real.sqrt (2*Real.pi)) * ((6 - t) * (∫ s in (0:ℝ)..(kv * t), Real.exp (-(s^2/2))))
      have e2 : (∫ s in (0:ℝ)..(Real.pi * t / (2 * (690129 / 100000))), Real.exp (-(s^2)/2))
          = (∫ s in (0:ℝ)..(kv * t), Real.exp (-(s^2/2))) := by
        rw [harg t]
        apply intervalIntegral.integral_congr
        intro s hs
        have hss : -(s^2)/2 = -(s^2/2) := by ring
        simp only [hss]
      rw [e2]
      ring
    rw [h1, intervalIntegral.integral_const_mul]
  rw [hstep]
  have hM := outer_integral
  have hB : (7.519855032:ℝ) ≤ 3 * Real.sqrt (2 * Real.pi) := by
    have hsq : (7.519855032:ℝ)^2 ≤ 18 * (3.14159265358979323846:ℝ) := by norm_num
    have hpi : (3.14159265358979323846:ℝ) < Real.pi := Real.pi_gt_d20
    have hsq2 : (7.519855032:ℝ)^2 ≤ 18 * Real.pi := by linarith
    have h0 : (0:ℝ) ≤ 7.519855032 := by norm_num
    have hsqrt : Real.sqrt (18*Real.pi) = (3:ℝ) * Real.sqrt (2 * Real.pi) := by
      rw [show (18:ℝ)*Real.pi = 3^2 * (2*Real.pi) by ring,
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3^2), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]
    rw [← hsqrt, ← Real.sqrt_sq h0]
    exact Real.sqrt_le_sqrt hsq2
  have hMM : ∫ t in (0:ℝ)..6, (6 - t) * (∫ s in (0:ℝ)..(kv * t), Real.exp (-(s^2/2)))
      ≤ 3 * Real.sqrt (2 * Real.pi) := le_trans hM hB
  have hfin : (1/12:ℝ) * ((4 / Real.sqrt (2*Real.pi)) *
      ∫ t in (0:ℝ)..6, (6 - t) * (∫ s in (0:ℝ)..(kv * t), Real.exp (-(s^2/2)))) ≤ 1 := by
    have h1 : (1/12:ℝ) * ((4 / Real.sqrt (2*Real.pi)) *
        ∫ t in (0:ℝ)..6, (6 - t) * (∫ s in (0:ℝ)..(kv * t), Real.exp (-(s^2/2))))
        ≤ (1/12:ℝ) * ((4 / Real.sqrt (2*Real.pi)) * (3 * Real.sqrt (2*Real.pi))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left hMM
      positivity
    have h2 : (1/12:ℝ) * ((4 / Real.sqrt (2*Real.pi)) * (3 * Real.sqrt (2*Real.pi))) = 1 := by
      have hpos : (0:ℝ) < Real.sqrt (2*Real.pi) := Real.sqrt_pos.2 (by positivity)
      field_simp
      ring
    linarith [h1, h2]
  exact hfin