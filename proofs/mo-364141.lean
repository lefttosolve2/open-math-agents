import OMAStatements.S_mo_364141

open Set Filter MeasureTheory
open scoped Topology Nat

private noncomputable def besselCoeff (d k : ℕ) (x : ℝ) : ℝ :=
  x^k / ((k.factorial : ℝ) * ((k + d).factorial : ℝ))

private noncomputable def bessel (d : ℕ) (x : ℝ) : ℝ :=
  ∑' k, besselCoeff d k (-x)

private theorem coeff_summable (d : ℕ) (x : ℝ) :
    Summable (fun k => besselCoeff d k x) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|) (fun k => ?_)
  have hp : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have hq : (1 : ℝ) ≤ ((k + d).factorial : ℝ) := by exact_mod_cast (k + d).factorial_pos
  rw [Real.norm_eq_abs, besselCoeff, abs_div, abs_pow, abs_of_pos (mul_pos hp (by linarith))]
  apply div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) hp
  simpa using mul_le_mul_of_nonneg_left hq hp.le

private theorem bessel_zero (d : ℕ) : bessel d 0 = 1 / (d.factorial : ℝ) := by
  rw [bessel, tsum_eq_single 0]
  · simp [besselCoeff]
  · intro k hk
    simp [besselCoeff, zero_pow hk]

private theorem hasDerivAt_real_div_const {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (c : ℝ) :
    HasDerivAt (fun y => f y / c) (f' / c) x := by
  have h := hf.const_smul c⁻¹
  change HasDerivAt (fun y => c⁻¹ * f y) (c⁻¹ * f') x at h
  simpa only [div_eq_mul_inv, mul_comm] using h

private theorem bessel_deriv (d : ℕ) {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (bessel d) (-bessel (d + 1) x) x := by
  let g (k : ℕ) (z : ℝ) := besselCoeff d k (-z)
  let g' (k : ℕ) (z : ℝ) := match k with
    | 0 => 0
    | j + 1 => -besselCoeff (d + 1) j (-z)
  have hderiv (k : ℕ) (z : ℝ) : HasDerivAt (g k) (g' k z) z := by
    cases k with
    | zero => simpa [g, g', besselCoeff] using hasDerivAt_const z (1 / (d.factorial : ℝ))
    | succ j =>
      let den := (((j + 1).factorial : ℝ) * ((j + 1 + d).factorial : ℝ))
      have hneg : HasDerivAt (fun x : ℝ => -x) (-1) z := (hasDerivAt_id z).neg
      have h := hasDerivAt_real_div_const (hneg.pow (j + 1)) den
      have heq : ((j + 1 : ℕ) : ℝ) * (-z)^j * (-1) / den =
          -besselCoeff (d + 1) j (-z) := by
        have hj : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
        have hq : (0 : ℝ) < ((j + 1 + d).factorial : ℝ) := by
          exact_mod_cast (j + 1 + d).factorial_pos
        have hn : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        dsimp [den, besselCoeff]
        rw [show j + (d + 1) = j + 1 + d by ac_rfl, Nat.factorial_succ j]
        push_cast
        field_simp
        <;> ring
      have hd : HasDerivAt (fun x : ℝ => (-x)^(j + 1) / den)
          (((j + 1 : ℕ) : ℝ) * (-z)^j * (-1) / den) z := by
        simpa only [Pi.pow_apply, Nat.add_sub_cancel] using h
      rw [heq] at hd
      exact hd
  let u (k : ℕ) : ℝ := match k with
    | 0 => 0
    | j + 1 => besselCoeff (d + 1) j 2
  have hu : Summable u := by
    apply (summable_nat_add_iff 1).mp
    exact coeff_summable (d + 1) 2
  have hbound (k : ℕ) (z : ℝ) (hz : z ∈ Ioo (-2 : ℝ) 2) : ‖g' k z‖ ≤ u k := by
    cases k with
    | zero => simp [g', u]
    | succ j =>
      have hz' : |z| ≤ 2 := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
      have hpos : (0 : ℝ) < (j.factorial : ℝ) * ((j + (d + 1)).factorial : ℝ) := by
        exact mul_pos (by exact_mod_cast j.factorial_pos)
          (by exact_mod_cast (j + (d + 1)).factorial_pos)
      simp only [g', u, besselCoeff, Real.norm_eq_abs, abs_neg, abs_div, abs_pow, abs_of_pos hpos]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz' _) hpos.le
  have hh := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo (-2 : ℝ) 2).isPreconnected (fun k z _ => hderiv k z) hbound
    (show (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num) (coeff_summable d (-0)) hx
  have hsum : Summable (fun k => g' k x) := Summable.of_norm_bounded hu (fun k => hbound k x hx)
  have heq : (∑' k, g' k x) = -bessel (d + 1) x := by
    rw [← hsum.sum_add_tsum_nat_add 1]
    simp [g', bessel, tsum_neg]
  rw [heq] at hh
  exact hh

private theorem bessel_identity (x : ℝ) : bessel 1 x - x * bessel 2 x = bessel 0 x := by
  have h (d : ℕ) := (coeff_summable d (-x)).sum_add_tsum_nat_add 1
  have ht (d : ℕ) : Summable (fun k => besselCoeff d (k + 1) (-x)) :=
    (summable_nat_add_iff 1).2 (coeff_summable d (-x))
  calc
    _ = 1 + ∑' k, (besselCoeff 1 (k + 1) (-x) - x * besselCoeff 2 k (-x)) := by
      rw [(ht 1).tsum_sub ((coeff_summable 2 (-x)).mul_left x), tsum_mul_left]
      unfold bessel
      rw [← h 1]
      norm_num [besselCoeff] <;> ring
    _ = bessel 0 x := by
      unfold bessel
      rw [← h 0]
      simp only [Finset.sum_range_one]
      have hz : besselCoeff 0 0 (-x) = 1 := by norm_num [besselCoeff]
      rw [hz]
      congr 1
      apply tsum_congr
      intro k
      have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
      have hk' : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      simp only [besselCoeff, Nat.add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, pow_succ]
      field_simp
      <;> ring

private theorem coeff_nonincreasing (d : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    Antitone (fun k => besselCoeff d k x) := by
  apply antitone_nat_of_succ_le
  intro k
  have h₁ : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have h₂ : (1 : ℝ) ≤ ((k + d).factorial : ℝ) := by exact_mod_cast (k + d).factorial_pos
  have hp : (0 : ℝ) < k.factorial * ((k + d).factorial : ℝ) := by positivity
  have hmul : (1 : ℝ) ≤ ((k : ℝ) + 1) * (((k + d : ℕ) : ℝ) + 1) := by
    exact one_le_mul_of_one_le_of_one_le
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith [Nat.cast_nonneg (α := ℝ) (k + d)])
  have hden : ((k.factorial : ℝ) * ((k + d).factorial : ℝ)) ≤
      ((k + 1).factorial : ℝ) * ((k + 1 + d).factorial : ℝ) := by
    rw [show k + 1 + d = (k + d) + 1 by ac_rfl, Nat.factorial_succ, Nat.factorial_succ]
    push_cast at hmul ⊢
    nlinarith only [mul_le_mul_of_nonneg_right hmul hp.le]
  unfold besselCoeff
  calc
    _ ≤ x^k / ((k + 1).factorial * ((k + 1 + d).factorial : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_succ x k ▸ mul_le_of_le_one_right (pow_nonneg hx.1 k) hx.2
    _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg hx.1 k) hp hden

private theorem alternating_bessel (d : ℕ) (x : ℝ) :
    (∑' k, (-1 : ℝ)^k * besselCoeff d k x) = bessel d x := by
  unfold bessel
  apply tsum_congr
  intro k
  dsimp [besselCoeff]
  rw [← mul_div_assoc, ← mul_pow, neg_one_mul]

private theorem bessel_lower (d : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    besselCoeff d 0 x - besselCoeff d 1 x ≤ bessel d x := by
  have h := (coeff_nonincreasing d hx).alternating_series_le_tendsto
    (coeff_summable d x).tendsto_alternating_series_tsum 1
  rw [alternating_bessel] at h
  change (∑ i ∈ Finset.range 2, (-1 : ℝ)^i * besselCoeff d i x) ≤ _ at h
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    one_mul, neg_one_mul, sub_eq_add_neg] using h

private theorem bessel_one_upper : bessel 0 1 ≤ 1 / 4 := by
  have hm := coeff_nonincreasing 0 (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  have h := hm.tendsto_le_alternating_series (coeff_summable 0 1).tendsto_alternating_series_tsum 1
  rw [alternating_bessel] at h
  change bessel 0 1 ≤ ∑ i ∈ Finset.range 3, (-1 : ℝ)^i * besselCoeff 0 i 1 at h
  norm_num [besselCoeff, Finset.sum_range_succ, Nat.factorial_succ] at h ⊢
  exact h

private theorem bessel_pos_norm {x : ℝ} (hx : x ∈ Icc 0 1) :
    1 / 2 ≤ bessel 1 x := by
  have hh := bessel_lower 1 hx
  norm_num [besselCoeff, Nat.factorial_succ] at hh
  linarith [hx.2]

private theorem bessel_continuous (d : ℕ) : ContinuousOn (bessel d) (Icc 0 1) :=
  fun x hx => (bessel_deriv d (show x ∈ Ioo (-2 : ℝ) 2 from
    ⟨by linarith [hx.1], by linarith [hx.2]⟩)).continuousAt.continuousWithinAt

private theorem exists_bessel_root : ∃ eigenvalue ∈ Ioc (0 : ℝ) 1,
    bessel 0 eigenvalue = eigenvalue / 2 * bessel 1 eigenvalue := by
  let e (x : ℝ) := bessel 0 x - x / 2 * bessel 1 x
  have hc : ContinuousOn e (Icc 0 1) := (bessel_continuous 0).sub
    ((continuous_id.continuousOn.div_const 2).mul (bessel_continuous 1))
  have h0 : e 0 = 1 := by simp [e, bessel_zero]
  have h1 : e 1 ≤ 0 := by
    dsimp [e]
    linarith [bessel_one_upper, bessel_pos_norm (show (1 : ℝ) ∈ Icc 0 1 by norm_num)]
  have hmem : (0 : ℝ) ∈ Icc (e 1) (e 0) := ⟨h1, by rw [h0]; norm_num⟩
  obtain ⟨eigenvalue, heigenvalue, hroot⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hc hmem
  have heigenvalue0 : 0 < eigenvalue := by
    by_contra! h
    have heq := le_antisymm h heigenvalue.1
    rw [heq, h0] at hroot
    norm_num at hroot
  exact ⟨eigenvalue, ⟨heigenvalue0, heigenvalue.2⟩, sub_eq_zero.mp hroot⟩

private noncomputable def primitive (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, s * f s

private theorem primitive_average (f : ℝ → ℝ) (r : ℝ) :
    primitive f r = r^2 * (∫ s in (0 : ℝ)..1, s * f (r * s)) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (f := fun s => s * f s) r
    (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  change r * (∫ s in (0 : ℝ)..1, (r * s) * f (r * s)) = primitive f r at h
  simp only [mul_assoc, intervalIntegral.integral_const_mul] at h
  simpa only [pow_two, mul_assoc] using h.symm

private noncomputable def energy (f : ℝ → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, r * (f r)^2

private noncomputable def numerator (f : ℝ → ℝ) : ℝ :=
  4 * (∫ r in (0 : ℝ)..1, (primitive f r)^2 / r) + (primitive f 1)^2

private theorem sharp_bessel {eigenvalue : ℝ} (heigenvalue : eigenvalue ∈ Ioc (0 : ℝ) 1)
    (hroot : bessel 0 eigenvalue = eigenvalue / 2 * bessel 1 eigenvalue) :
    IsLeast { C : ℝ | ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
      numerator f ≤ C * energy f } eigenvalue⁻¹ := by
  let F (r : ℝ) := bessel 0 (eigenvalue * r^2)
  let H (r : ℝ) := bessel 1 (eigenvalue * r^2) / 2
  let G (r : ℝ) := r^2 * H r
  let q (r : ℝ) := F r / H r
  have harg (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : eigenvalue * r^2 ∈ Icc 0 1 := by
    have hsq : r^2 ≤ 1 := by nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
    exact ⟨mul_nonneg heigenvalue.1.le (sq_nonneg r),
      (mul_le_of_le_one_right heigenvalue.1.le hsq).trans heigenvalue.2⟩
  have hord (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : eigenvalue * r^2 ∈ Ioo (-2 : ℝ) 2 :=
    ⟨by linarith [(harg r hr).1], by linarith [(harg r hr).2]⟩
  have hcF : ContinuousOn F (Icc 0 1) := (bessel_continuous 0).comp (by fun_prop) harg
  have hcH : ContinuousOn H (Icc 0 1) := ((bessel_continuous 1).comp
    (f := fun r : ℝ => eigenvalue * r^2) (by fun_prop) harg).div_const 2
  have hH (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : 0 < H r := by
    dsimp [H]
    linarith [bessel_pos_norm (harg r hr)]
  have hcG : ContinuousOn G (Icc 0 1) := (continuous_id.pow 2).continuousOn.mul hcH
  have hcq : ContinuousOn q (Icc 0 1) := hcF.div hcH (fun r hr => (hH r hr).ne')
  have hq1 : q 1 = eigenvalue := by
    apply (div_eq_iff (hH 1 (by norm_num)).ne').2
    change bessel 0 (eigenvalue * (1 : ℝ)^2) =
      eigenvalue * (bessel 1 (eigenvalue * (1 : ℝ)^2) / 2)
    simp only [one_pow, mul_one]
    rw [hroot]
    ring
  have hsquare (r : ℝ) : HasDerivAt (fun s : ℝ => s^2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hargderiv (r : ℝ) : HasDerivAt (fun s : ℝ => eigenvalue * s ^ 2)
      (2 * eigenvalue * r) r := by
    have h := (hsquare r).const_smul eigenvalue
    change HasDerivAt (fun s : ℝ => eigenvalue * s ^ 2) (eigenvalue * (2 * r)) r at h
    rwa [show eigenvalue * (2 * r) = 2 * eigenvalue * r by ring] at h
  have hF' (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivAt F (-4 * eigenvalue * r * H r) r := by
    have hh := (bessel_deriv 0 (hord r hr)).scomp r (hargderiv r)
    have heq : (2 * eigenvalue * r) • (-bessel 1 (eigenvalue * r^2)) =
        -4 * eigenvalue * r * H r := by simp only [smul_eq_mul, H]; ring
    rwa [heq] at hh
  have hG' (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : HasDerivAt G (r * F r) r := by
    have hh : HasDerivAt H (-bessel 2 (eigenvalue * r^2) * (2 * eigenvalue * r) / 2) r := by
      have h := hasDerivAt_real_div_const ((bessel_deriv 1 (hord r hr)).scomp r (hargderiv r)) 2
      simpa only [H, Function.comp_apply, smul_eq_mul, mul_comm] using h
    have hg := (hsquare r).mul hh
    have heq : (2 * r) * H r +
        r^2 * (-bessel 2 (eigenvalue * r^2) * (2 * eigenvalue * r) / 2) = r * F r := by
      dsimp [F, H]
      rw [← bessel_identity (eigenvalue * r^2)]
      ring
    rwa [heq] at hg
  have hsolve (f : ℝ → ℝ) (hf : Continuous f) :
      energy f = eigenvalue * numerator f +
        ∫ r in (0 : ℝ)..1, r * (f r - q r * (∫ s in (0 : ℝ)..1, s * f (r * s)))^2 := by
    let u (r : ℝ) := ∫ s in (0 : ℝ)..1, s * f (r * s)
    have hcu : Continuous u :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun r s : ℝ => s * f (r * s)) (by
          change Continuous (fun p : ℝ × ℝ => p.2 * f (p.1 * p.2))
          fun_prop) 0 1
    have hu (r : ℝ) : primitive f r = r^2 * u r := primitive_average f r
    have hnum : numerator f =
        4 * (∫ r in (0 : ℝ)..1, r^3 * (u r)^2) + (u 1)^2 := by
      unfold numerator
      rw [hu 1, one_pow, one_mul]
      congr 2
      apply intervalIntegral.integral_congr
      intro r _
      change (primitive f r)^2 / r = r^3 * (u r)^2
      rw [hu]
      by_cases hr : r = 0
      · simp [hr]
      · field_simp
        <;> ring
    let D (r : ℝ) := q r * r^2 * (u r)^2
    let A (r : ℝ) := r * (f r)^2
    let B (r : ℝ) := r * (f r - q r * u r)^2
    let J (r : ℝ) := r^3 * (u r)^2
    have hA : Continuous A := by dsimp [A]; fun_prop
    have hB : ContinuousOn B (Icc 0 1) :=
      continuous_id.continuousOn.mul ((hf.continuousOn.sub (hcq.mul hcu.continuousOn)).pow 2)
    have hJ : Continuous J := by dsimp [J]; fun_prop
    have hD : ContinuousOn D (Icc 0 1) := (hcq.mul
      ((continuous_id.pow 2).continuousOn)).mul ((hcu.pow 2).continuousOn)
    have hD' (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
        HasDerivAt D (A r - B r - 4 * eigenvalue * J r) r := by
      have hr' : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
      have hp : HasDerivAt (primitive f) (r * f r) r :=
        ((continuous_id.mul hf).integral_hasStrictDerivAt 0 r).hasDerivAt
      have hpos : 0 < G r := mul_pos (sq_pos_of_pos hr.1) (hH r hr')
      have hquot := ((hF' r hr').mul (hp.pow 2)).div (hG' r hr') hpos.ne'
      have hEq : D = fun r => (F r * (primitive f r)^2) / G r := by
        funext x
        rw [hu]
        dsimp [D, G, q]
        by_cases hx : x = 0
        · simp [hx]
        by_cases hh : H x = 0
        · simp [hh]
        field_simp
        <;> ring
      have heq : ((-4 * eigenvalue * r * H r * (primitive f r)^2 +
          F r * (2 * (primitive f r) * (r * f r))) * G r -
          F r * (primitive f r)^2 * (r * F r)) / (G r)^2 =
          A r - B r - 4 * eigenvalue * J r := by
        rw [hu]
        dsimp [A, B, J, G, q]
        have hhn := (hH r hr').ne'
        have hrn := hr.1.ne'
        field_simp
        <;> ring
      simp only [Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hquot
      rw [hEq]
      rwa [heq] at hquot
    have h0 : D 0 = 0 := by simp [D]
    have h1 : D 1 = eigenvalue * (u 1)^2 := by simp [D, hq1]
    have hBi : IntervalIntegrable B volume 0 1 := hB.intervalIntegrable_of_Icc zero_le_one
    have hAi : IntervalIntegrable A volume 0 1 := hA.intervalIntegrable 0 1
    have hJi : IntervalIntegrable J volume 0 1 := hJ.intervalIntegrable 0 1
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hD hD'
      ((hAi.sub hBi).sub (hJi.const_mul (4 * eigenvalue)))
    rw [intervalIntegral.integral_sub (hAi.sub hBi) (hJi.const_mul _),
      intervalIntegral.integral_sub hAi hBi, intervalIntegral.integral_const_mul,
      h0, h1, sub_zero] at hh
    rw [hnum]
    change (∫ r in (0 : ℝ)..1, A r) =
      eigenvalue * (4 * (∫ r in (0 : ℝ)..1, J r) + (u 1)^2) + (∫ r in (0 : ℝ)..1, B r)
    linarith only [hh]
  let clamp (r : ℝ) := max 0 (min r 1)
  have hclamp : Continuous clamp := by dsimp [clamp]; fun_prop
  have hmaps : MapsTo clamp univ (Icc 0 1) := fun r _ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hclamp_eq (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : clamp r = r := by
    simp [clamp, min_eq_left hr.2, max_eq_right hr.1]
  have hcongr {f g : ℝ → ℝ} (h : EqOn f g (Icc 0 1)) :
      numerator f = numerator g ∧ energy f = energy g := by
    have hp (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : primitive f r = primitive g r := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hr.1]
      intro s hs
      change s * f s = s * g s
      rw [h ⟨hs.1, hs.2.trans hr.2⟩]
    constructor
    · unfold numerator
      rw [hp 1 (by norm_num)]
      congr 2
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro r hr
      change (primitive f r)^2 / r = (primitive g r)^2 / r
      rw [hp r hr]
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro r hr
      change r * (f r)^2 = r * (g r)^2
      rw [h hr]
  have hglobal (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) : Continuous (f ∘ clamp) :=
    hf.comp_continuous hclamp (fun r => hmaps (mem_univ r))
  have heqOn (f : ℝ → ℝ) : EqOn f (f ∘ clamp) (Icc 0 1) := by
    intro r hr
    simp [hclamp_eq r hr]
  constructor
  · intro f hf
    obtain ⟨hn, he⟩ := hcongr (heqOn f)
    rw [hn, he, inv_mul_eq_div]
    apply (le_div_iff₀ heigenvalue.1).2
    have hnonneg := intervalIntegral.integral_nonneg (μ := volume) zero_le_one
      (f := fun r : ℝ => r * ((f ∘ clamp) r - q r * (∫ s in (0 : ℝ)..1, s * (f ∘ clamp) (r * s)))^2)
      (fun r hr => mul_nonneg hr.1 (sq_nonneg _))
    linarith only [hsolve (f ∘ clamp) (hglobal f hf), hnonneg]
  · intro C hC
    let f := F ∘ clamp
    have hf : Continuous f := hglobal F hcF
    have hF_eq (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : f r = F r := (heqOn F hr).symm
    have hp (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : primitive f r = G r := by
      have hi : IntervalIntegrable (fun s : ℝ => s * F s) volume 0 r :=
        ((continuous_id.continuousOn.mul hcF).mono
          (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
      have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
        (hcG.mono (Icc_subset_Icc_right hr.2))
        (fun s hs => hG' s ⟨hs.1.le, hs.2.le.trans hr.2⟩) hi
      have hG0 : G 0 = 0 := by simp [G]
      unfold primitive
      rw [hG0, sub_zero] at hh
      rw [← hh]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hr.1]
      intro s hs
      change s * f s = s * F s
      rw [hF_eq s ⟨hs.1, hs.2.trans hr.2⟩]
    have hz : (∫ r in (0 : ℝ)..1, r * (f r - q r * (∫ s in (0 : ℝ)..1, s * f (r * s)))^2) = 0 := by
      calc
        _ = ∫ r in (0 : ℝ)..1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
          intro r hr
          have hr' : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
          have hh := (primitive_average f r).symm.trans (hp r hr')
          have hAvg : (∫ s in (0 : ℝ)..1, s * f (r * s)) = H r :=
            mul_left_cancel₀ (sq_pos_of_pos hr.1).ne' hh
          change r * (f r - q r * (∫ s in (0 : ℝ)..1, s * f (r * s)))^2 = 0
          rw [hAvg, hF_eq r hr']
          simp [q, (hH r hr').ne']
        _ = 0 := intervalIntegral.integral_zero
    have he : energy f = eigenvalue * numerator f := by simpa [hz] using hsolve f hf
    have hepos : 0 < energy f := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on
        ((continuous_id.mul (hf.pow 2)).intervalIntegrable 0 1) _ zero_lt_one
      intro r hr
      have hr' : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
      have hh := bessel_lower 0 (harg r hr')
      have hlt : eigenvalue * r^2 < 1 := calc
        _ ≤ r^2 := mul_le_of_le_one_left (sq_nonneg _) heigenvalue.2
        _ < 1 := by nlinarith [mul_nonneg hr.1.le (sub_nonneg.mpr hr.2.le), hr.2]
      norm_num [besselCoeff] at hh
      change 0 < r * (f r)^2
      rw [hF_eq r hr']
      exact mul_pos hr.1 (sq_pos_of_pos (by dsimp [F]; linarith))
    have hh := hC f hf.continuousOn
    have hnumpos : 0 < numerator f := by
      by_contra! hn
      linarith [mul_nonpos_of_nonneg_of_nonpos heigenvalue.1.le hn]
    rw [he] at hh
    have hc : 1 ≤ C * eigenvalue := by
      apply le_of_mul_le_mul_right _ hnumpos
      simpa only [one_mul, mul_assoc] using hh
    exact (inv_le_iff_one_le_mul₀ heigenvalue.1).2 hc

theorem OMA.solution : type_of% @OMA.S_mo_364141.main := by
  obtain ⟨eigenvalue, heigenvalue, hroot⟩ := exists_bessel_root
  refine ⟨eigenvalue, heigenvalue, ?_, sharp_bessel heigenvalue hroot⟩
  simpa [bessel, besselCoeff, pow_two] using hroot
