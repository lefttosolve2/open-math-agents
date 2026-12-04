import OMAStatements.S_mo_269405

-- Credit: @menelikbaye-digitalmethod

open Real Set MeasureTheory OMA.S_mo_269405

noncomputable section

/-- All sine and cosine truncations used below alternate on the positive half-line.
Each difference vanishes at zero and its derivative is the preceding difference. -/
private lemma from_derivative {f : ℝ → ℝ} (hf : Differentiable ℝ f) (h0 : 0 ≤ f 0)
    (hd : ∀ x, 0 ≤ x → 0 ≤ deriv f x) : ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hm := monotoneOn_of_deriv_nonneg (f := f) (convex_Ici (0:ℝ))
    hf.continuous.continuousOn hf.differentiableOn (fun x hx => hd x (interior_subset hx))
  exact fun x hx => h0.trans (hm (show (0:ℝ) ∈ Ici 0 by simp) hx hx)

private lemma taylor_signs (t : ℝ) (ht : 0 ≤ t) :
    (t - t^3/6 + t^5/120 - t^7/5040 + t^9/362880 - t^11/39916800 + t^13/6227020800 - t^15/1307674368000 ≤ sin t) ∧ (sin t ≤ t - t^3/6 + t^5/120 - t^7/5040 + t^9/362880 - t^11/39916800 + t^13/6227020800) := by
  have h0 (x : ℝ) (_ : 0 ≤ x) : 0 ≤ 1 - cos x := sub_nonneg.mpr (cos_le_one x)
  have h1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x) - sin x := by
    apply from_derivative (f := fun x => (x) - sin x) (by fun_prop) (by norm_num)
    intro x hx
    simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_div_const, deriv_fun_pow,
      deriv_id'', deriv_const, Real.deriv_sin, Real.deriv_cos, Pi.neg_apply]
    linarith only [h0 x hx]
  have h2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2) := by
    apply from_derivative (f := fun x => cos x - (1 - x^2/2)) (by fun_prop) (by norm_num)
    intro x hx
    simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_div_const, deriv_fun_pow,
      deriv_id'', deriv_const, Real.deriv_sin, Real.deriv_cos, Pi.neg_apply]
    linarith only [h1 x hx]
  have h3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - (x - x^3/6) := by
    apply from_derivative (f := fun x => sin x - (x - x^3/6)) (by fun_prop) (by norm_num)
    intro x hx
    simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_div_const, deriv_fun_pow,
      deriv_id'', deriv_const, Real.deriv_sin, Real.deriv_cos, Pi.neg_apply]
    linarith only [h2 x hx]
  have h4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x^2/2 + x^4/24) - cos x := by
    apply from_derivative (f := fun x => (1 - x^2/2 + x^4/24) - cos x) (by fun_prop) (by norm_num)
    intro x hx
    simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_div_const, deriv_fun_pow,
      deriv_id'', deriv_const, Real.deriv_sin, Real.deriv_cos, Pi.neg_apply]
    linarith only [h3 x hx]
  have h5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x - x^3/6 + x^5/120) - sin x := by
    apply from_derivative (f := fun x => (x - x^3/6 + x^5/120) - sin x) (by fun_prop) (by norm_num)
    intro x hx
    simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_div_const, deriv_fun_pow,
      deriv_id'', deriv_const, Real.deriv_sin, Real.deriv_cos, Pi.neg_apply]
    linarith only [h4 x hx]
  have h6 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720) := by
    apply from_derivative (f := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720)) (by fun_prop) (by norm_num)
    intro x hx
    simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_div_const, deriv_fun_pow,
      deriv_id'', deriv_const, Real.deriv_sin, Real.deriv_cos, Pi.neg_apply]
    linarith only [h5 x hx]
  have h7 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - (x - x^3/6 + x^5/120 - x^7/5040) := by
    apply from_derivative (f := fun x => sin x - (x - x^3/6 + x^5/120 - x^7/5040)) (by fun_prop) (by norm_num)
    intro x hx
    simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_div_const, deriv_fun_pow,
      deriv_id'', deriv_const, Real.deriv_sin, Real.deriv_cos, Pi.neg_apply]
    linarith only [h6 x hx]
  have h8 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x := by
    apply from_derivative (f := fun x => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x) (by fun_prop) (by norm_num)
    intro x hx
    simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_div_const, deriv_fun_pow,
      deriv_id'', deriv_const, Real.deriv_sin, Real.deriv_cos, Pi.neg_apply]
    linarith only [h7 x hx]
  have h9 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x := by
    apply from_derivative (f := fun x => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x) (by fun_prop) (by norm_num)
    intro x hx
    simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_div_const, deriv_fun_pow,
      deriv_id'', deriv_const, Real.deriv_sin, Real.deriv_cos, Pi.neg_apply]
    linarith only [h8 x hx]
  have h10 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800) := by
    apply from_derivative (f := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800)) (by fun_prop) (by norm_num)
    intro x hx
    simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_div_const, deriv_fun_pow,
      deriv_id'', deriv_const, Real.deriv_sin, Real.deriv_cos, Pi.neg_apply]
    linarith only [h9 x hx]
  have h11 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800) := by
    apply from_derivative (f := fun x => sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800)) (by fun_prop) (by norm_num)
    intro x hx
    simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_div_const, deriv_fun_pow,
      deriv_id'', deriv_const, Real.deriv_sin, Real.deriv_cos, Pi.neg_apply]
    linarith only [h10 x hx]
  have h12 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600) - cos x := by
    apply from_derivative (f := fun x => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600) - cos x) (by fun_prop) (by norm_num)
    intro x hx
    simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_div_const, deriv_fun_pow,
      deriv_id'', deriv_const, Real.deriv_sin, Real.deriv_cos, Pi.neg_apply]
    linarith only [h11 x hx]
  have h13 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800) - sin x := by
    apply from_derivative (f := fun x => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800) - sin x) (by fun_prop) (by norm_num)
    intro x hx
    simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_div_const, deriv_fun_pow,
      deriv_id'', deriv_const, Real.deriv_sin, Real.deriv_cos, Pi.neg_apply]
    linarith only [h12 x hx]
  have h14 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200) := by
    apply from_derivative (f := fun x => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800 + x^12/479001600 - x^14/87178291200)) (by fun_prop) (by norm_num)
    intro x hx
    simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_div_const, deriv_fun_pow,
      deriv_id'', deriv_const, Real.deriv_sin, Real.deriv_cos, Pi.neg_apply]
    linarith only [h13 x hx]
  have h15 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000) := by
    apply from_derivative (f := fun x => sin x - (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880 - x^11/39916800 + x^13/6227020800 - x^15/1307674368000)) (by fun_prop) (by norm_num)
    intro x hx
    simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_div_const, deriv_fun_pow,
      deriv_id'', deriv_const, Real.deriv_sin, Real.deriv_cos, Pi.neg_apply]
    linarith only [h14 x hx]
  exact ⟨sub_nonneg.mp (h15 t ht), sub_nonneg.mp (h13 t ht)⟩

/-- Divide the degree-15 lower Taylor bound for sine by its argument. -/
private def lowerSinc (x : ℝ) := 1 +
    (-1/6:ℝ)*x^2 +
    (1/120:ℝ)*x^4 +
    (-1/5040:ℝ)*x^6 +
    (1/362880:ℝ)*x^8 +
    (-1/39916800:ℝ)*x^10 +
    (1/6227020800:ℝ)*x^12 +
    (-1/1307674368000:ℝ)*x^14
/-- Truncate the formal reciprocal of the preceding polynomial at degree 24.
The certificate below controls the tail uniformly on the unit interval. -/
private def reciprocal (x : ℝ) := 1 +
    (1/6:ℝ)*x^2 +
    (7/360:ℝ)*x^4 +
    (31/15120:ℝ)*x^6 +
    (127/604800:ℝ)*x^8 +
    (73/3421440:ℝ)*x^10 +
    (1414477/653837184000:ℝ)*x^12 +
    (8191/37362124800:ℝ)*x^14 +
    (3485831/156920924160000:ℝ)*x^16 +
    (1780091/790881457766400:ℝ)*x^18 +
    (991988329/4349848017715200000:ℝ)*x^20 +
    (120611459/5219817621258240000:ℝ)*x^22 +
    (667239508421/285002042120699904000000:ℝ)*x^24
private def majorant (x : ℝ) := x*(1-x/3.14159265359)*(reciprocal x + 0.000000000005)

private lemma bound_product (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    1 ≤ lowerSinc x * (reciprocal x + 0.000000000005) := by
  have pw (n : ℕ) : x^n ≤ 1 := pow_le_one₀ hx h1
  have pn (n : ℕ) : 0 ≤ x^n := pow_nonneg hx n
  unfold lowerSinc reciprocal
  linarith only [pw 2, pn 4, pw 6, pn 8, pw 10, pn 12, pw 14, pw 26, pn 28, pw 30, pn 32, pw 34, pn 36, pw 38 ]

private lemma majorizes (x : ℝ) (hx : 0 < x) (h1 : x < 1) :
    x^2*(π-x)/(π*sin x) ≤ majorant x := by
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_gt_d2])
  have hpoly : x * lowerSinc x ≤ sin x := by
    convert (taylor_signs x hx.le).1 using 1
    unfold lowerSinc
    ring
  have hr : 0 ≤ reciprocal x + 0.000000000005 := by
    unfold reciprocal
    positivity
  have hm : x ≤ sin x * (reciprocal x + 0.000000000005) := by
    calc
      x = x * 1 := (mul_one _).symm
      _ ≤ x * (lowerSinc x * (reciprocal x + 0.000000000005)) :=
        mul_le_mul_of_nonneg_left (bound_product x hx.le h1.le) hx.le
      _ = (x * lowerSinc x) * (reciprocal x + 0.000000000005) := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hpoly hr
  have hp : x/π ≥ x/3.14159265359 :=
    div_le_div_of_nonneg_left hx.le pi_pos (by linarith [pi_lt_d20])
  have hfac : 0 ≤ x*(1-x/π) := mul_nonneg hx.le (by
    have : x/π ≤ 1 := (div_le_one pi_pos).2 (by linarith [pi_gt_d2])
    linarith)
  calc
    x^2*(π-x)/(π*sin x) = (x*(1-x/π))*(x/sin x) := by field_simp
    _ ≤ (x*(1-x/π))*(reciprocal x + 0.000000000005) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).2 (by linarith only [hm])) hfac
    _ ≤ majorant x := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hp 1) hx.le) hr

private lemma comparison_lower : 0.427509655269 ≤ comparisonValue := by
  let p : ℝ := 3.14159265359
  have a := (taylor_signs (13*p/46) (by dsimp [p]; norm_num)).1
  have b := (taylor_signs (6*p/53) (by dsimp [p]; norm_num)).2
  have c := (abs_le.mp (Real.abs_sin_sub_sin_le (13*π/46) (13*p/46))).1
  have d := (abs_le.mp (Real.abs_sin_sub_sin_le (6*π/53) (6*p/53))).2
  have e : π ≤ p := by dsimp [p]; linarith only [pi_lt_d20]
  have scale (m n : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n) : m*π/n-m*p/n ≤ 0 :=
    sub_nonpos.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e hm) hn)
  rw [abs_of_nonpos (scale 13 46 (by norm_num) (by norm_num))] at c
  rw [abs_of_nonpos (scale 6 53 (by norm_num) (by norm_num))] at d
  unfold comparisonValue
  dsimp [p] at a b c d
  norm_num at a b
  linarith only [a,b,c,d,pi_gt_d20,pi_lt_d20]

private def primitive (x : ℝ) := ((200000000001/400000000000:ℝ)*x^2 -
      (66666666667/628318530718:ℝ)*x^3) +
    ((1/24:ℝ)*x^4 -
      (10000000000/942477796077:ℝ)*x^5) +
    ((7/2160:ℝ)*x^6 -
      (2500000000/2827433388231:ℝ)*x^7) +
    ((31/120960:ℝ)*x^8 -
      (38750000000/534384910375659:ℝ)*x^9) +
    ((127/6048000:ℝ)*x^10 -
      (3968750000/653137112681361:ℝ)*x^11) +
    ((73/41057280:ℝ)*x^12 -
      (5703125000/10916720311959891:ℝ)*x^13) +
    ((1414477/9153720576000:ℝ)*x^14 -
      (221012031250/4814273657574311931:ℝ)*x^15) +
    ((8191/597793996800:ℝ)*x^16 -
      (15998046875/3897269151369681087:ℝ)*x^17) +
    ((3485831/2824576634880000:ℝ)*x^18 -
      (272330546875/731769595951295413512:ℝ)*x^19) +
    ((1780091/15817629155328000:ℝ)*x^20 -
      (3476740234375/101908544783533034955408:ℝ)*x^21) +
    ((991988329/95696656389734400000:ℝ)*x^22 -
      (15499817640625/4911021300996925303565376:ℝ)*x^23) +
    ((120611459/125275622910197760000:ℝ)*x^24 -
      (376910809375/1281135991564415296582272:ℝ)*x^25) +
    ((667239508421/7410053095138197504000000:ℝ)*x^26 -
      (2085123463815625/75546027150570441208863415296:ℝ)*x^27)

private lemma integral_upper : integralValue ≤ 0.427509655125 := by
  have hc : Continuous majorant := by unfold majorant reciprocal; fun_prop
  have hd (x : ℝ) : HasDerivAt primitive (majorant x) x := by
    have h : DifferentiableAt ℝ primitive x := by unfold primitive; fun_prop
    have he : deriv primitive x = majorant x := by
      unfold primitive majorant reciprocal
      simp (disch := fun_prop) only [deriv_fun_sub, deriv_fun_add, deriv_fun_mul, deriv_div_const,
        deriv_fun_pow, deriv_id'', deriv_const]
      ring
    rw [← he]
    exact h.hasDerivAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun x _ => hd x) (hc.intervalIntegrable 0 1)
  by_cases hz : integralValue = 0
  · rw [hz]; norm_num
  unfold integralValue at hz ⊢
  calc
    _ ≤ ∫ t in (0:ℝ)..1, majorant t := intervalIntegral.integral_mono_on_of_le_Ioo
      (by norm_num) (intervalIntegral.intervalIntegrable_of_integral_ne_zero hz)
      (hc.intervalIntegrable 0 1) (fun x hx => majorizes x hx.1 hx.2)
    _ = _ := hi
    _ ≤ _ := by norm_num [primitive]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269405.main) := by
  intro h
  have hb := comparison_lower
  have hi := integral_upper
  have hp : 0 < comparisonValue := by linarith
  change |integralValue - comparisonValue| / |comparisonValue| ≤ _ at h
  rw [abs_of_pos hp, abs_of_neg (by linarith : integralValue - comparisonValue < 0)] at h
  have h' := (div_le_iff₀ hp).mp h
  norm_num at h'
  linarith
