import OMAStatements.S_mo_469464

namespace OMA.S_mo_469464

open MeasureTheory Set Filter Topology Complex
open scoped ContDiff ENNReal Convolution

noncomputable def A0 (M : ℝ) (c : ℂ) (y : ℝ) : ℂ := (y : ℂ) ^ c * (1 - (y : ℂ) / M) ^ 2

noncomputable def A1 (M : ℝ) (c : ℂ) (y : ℝ) : ℂ :=
  c * (y : ℂ) ^ (c - 1) * (1 - (y : ℂ) / M) ^ 2 + (y : ℂ) ^ c * (-(2 / (M : ℂ)) * (1 - (y : ℂ) / M))

noncomputable def A2 (M : ℝ) (c : ℂ) (y : ℝ) : ℂ :=
  c * ((c - 1) * (y : ℂ) ^ (c - 1 - 1)) * (1 - (y : ℂ) / M) ^ 2
    + 2 * (c * (y : ℂ) ^ (c - 1)) * (-(2 / (M : ℂ)) * (1 - (y : ℂ) / M))
    + (y : ℂ) ^ c * (2 / (M : ℂ) ^ 2)

lemma hasDerivAt_ofReal_cpow' (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (y : ℂ) ^ (c - 1)) y := by
  have h := ((hasDerivAt_id (y : ℂ)).cpow_const (c := c)
    (Complex.ofReal_mem_slitPlane.mpr hy)).comp_ofReal
  simpa using h

lemma hasDerivAt_A0 {M : ℝ} (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (A0 M c) (A1 M c y) y := by
  have h1 := hasDerivAt_ofReal_cpow' c hy
  have h2 : HasDerivAt (fun y : ℝ => (1 - (y : ℂ) / M) ^ 2)
      (2 * (1 - (y : ℂ) / M) * (-(1 / (M : ℂ)))) y := by
    have := (((hasDerivAt_id y).ofReal_comp).div_const (M : ℂ)).const_sub 1
    have := this.pow 2
    refine this.congr_deriv ?_
    (try simp only [id]); push_cast; ring
  have := h1.mul h2
  refine this.congr_deriv ?_
  simp only [A1]; ring

lemma hasDerivAt_A1 {M : ℝ} (c : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (A1 M c) (A2 M c y) y := by
  have h1 := hasDerivAt_ofReal_cpow' c hy
  have h1' := hasDerivAt_ofReal_cpow' (c - 1) hy
  have h2 : HasDerivAt (fun y : ℝ => (1 - (y : ℂ) / M) ^ 2)
      (2 * (1 - (y : ℂ) / M) * (-(1 / (M : ℂ)))) y := by
    have := (((hasDerivAt_id y).ofReal_comp).div_const (M : ℂ)).const_sub 1
    have := this.pow 2
    refine this.congr_deriv ?_
    (try simp only [id]); push_cast; ring
  have h3 : HasDerivAt (fun y : ℝ => -(2 / (M : ℂ)) * (1 - (y : ℂ) / M))
      (-(2 / (M : ℂ)) * (-(1 / (M : ℂ)))) y := by
    have := ((((hasDerivAt_id y).ofReal_comp).div_const (M : ℂ)).const_sub 1).const_mul
      (-(2 / (M : ℂ)))
    refine this.congr_deriv ?_
    push_cast; ring
  have := ((h1'.const_mul c).mul h2).add (h1.mul h3)
  refine this.congr_deriv ?_
  simp only [A2]; ring

lemma continuous_ofReal_cpow {c : ℂ} (hc : c = 0 ∨ 0 < c.re) :
    Continuous (fun y : ℝ => (y : ℂ) ^ c) := by
  rcases hc with hc | hc
  · subst hc; simp only [cpow_zero]; exact continuous_const
  · exact continuous_iff_continuousAt.mpr fun x => continuousAt_ofReal_cpow_const x c (Or.inl hc)

lemma continuous_A0 (M : ℝ) {c : ℂ} (hc0 : 0 < c.re) : Continuous (A0 M c) := by
  unfold A0
  exact (continuous_ofReal_cpow (Or.inr hc0)).mul (by fun_prop)

lemma continuous_A1 (M : ℝ) {c : ℂ} (hc0 : 0 < c.re) (hc1 : c - 1 = 0 ∨ 0 < (c - 1).re) :
    Continuous (A1 M c) := by
  unfold A1
  have := continuous_ofReal_cpow hc1
  have := continuous_ofReal_cpow (Or.inr hc0)
  fun_prop

lemma A0_zero (M : ℝ) {c : ℂ} (hc0 : 0 < c.re) : A0 M c 0 = 0 := by
  have : c ≠ 0 := by intro h; simp [h] at hc0
  simp [A0, zero_cpow this]

lemma A0_M {M : ℝ} (hM : M ≠ 0) (c : ℂ) : A0 M c M = 0 := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  simp [A0, div_self this]

lemma A1_M {M : ℝ} (hM : M ≠ 0) (c : ℂ) : A1 M c M = 0 := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  simp [A1, div_self this]

lemma ibp {M : ℝ} (hM : 0 < M) {c : ℂ} (hc0 : 0 < c.re) (hc1 : c - 1 = 0 ∨ 0 < (c - 1).re)
    (hA2 : IntervalIntegrable (A2 M c) volume 0 M) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (x : ℝ) :
    ∫ y in (0)..M, A0 M c y * deriv (deriv ψ) (x - y)
      = A1 M c 0 * ψ x + ∫ y in (0)..M, A2 M c y * ψ (x - y) := by
  obtain ⟨hd0, hd1⟩ := contDiff_infty_iff_deriv.mp hψ
  obtain ⟨hd1', hd2⟩ := contDiff_infty_iff_deriv.mp hd1
  have cA0 := continuous_A0 M hc0
  have cA1 := continuous_A1 M hc0 hc1
  have c0 : Continuous ψ := hψ.continuous
  have c1 : Continuous (deriv ψ) := hd1.continuous
  have c2 : Continuous (deriv (deriv ψ)) := hd2.continuous
  have dsub : ∀ (φ : ℝ → ℂ), Differentiable ℝ φ → ∀ y,
      HasDerivAt (fun y => φ (x - y)) (-(deriv φ (x - y))) y := by
    intro φ hφ y
    have := (hφ (x - y)).hasDerivAt.scomp y ((hasDerivAt_id y).const_sub x)
    simp only [neg_smul, one_smul] at this
    exact this
  -- step 1
  have s1 : ∫ y in (0)..M, (A1 M c y * deriv ψ (x - y) + A0 M c y * (-(deriv (deriv ψ) (x - y))))
      = A0 M c M * deriv ψ (x - M) - A0 M c 0 * deriv ψ (x - 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun y => A0 M c y * deriv ψ (x - y)) hM.le
    · exact (cA0.mul (c1.comp (continuous_const.sub continuous_id))).continuousOn
    · intro y hy
      exact (hasDerivAt_A0 c hy.1).mul (dsub _ hd1' y)
    · apply Continuous.intervalIntegrable
      exact (cA1.mul (c1.comp (continuous_const.sub continuous_id))).add
        (cA0.mul ((c2.comp (continuous_const.sub continuous_id)).neg))
  rw [A0_M hM.ne', A0_zero M hc0, intervalIntegral.integral_add] at s1
  rotate_left
  · exact (cA1.mul (c1.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  · exact (cA0.mul ((c2.comp (continuous_const.sub continuous_id)).neg)).intervalIntegrable _ _
  simp only [mul_neg, intervalIntegral.integral_neg, zero_mul, sub_zero] at s1
  -- step 2
  have s2 : ∫ y in (0)..M, (A2 M c y * ψ (x - y) + A1 M c y * (-(deriv ψ (x - y))))
      = A1 M c M * ψ (x - M) - A1 M c 0 * ψ (x - 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun y => A1 M c y * ψ (x - y)) hM.le
    · exact (cA1.mul (c0.comp (continuous_const.sub continuous_id))).continuousOn
    · intro y hy
      exact (hasDerivAt_A1 c hy.1).mul (dsub _ hd0 y)
    · apply IntervalIntegrable.add
      · exact hA2.mul_continuousOn (c0.comp (continuous_const.sub continuous_id)).continuousOn
      · exact (cA1.mul ((c1.comp (continuous_const.sub continuous_id)).neg)).intervalIntegrable _ _
  rw [A1_M hM.ne', intervalIntegral.integral_add] at s2
  rotate_left
  · exact hA2.mul_continuousOn (c0.comp (continuous_const.sub continuous_id)).continuousOn
  · exact (cA1.mul ((c1.comp (continuous_const.sub continuous_id)).neg)).intervalIntegrable _ _
  simp only [mul_neg, intervalIntegral.integral_neg, zero_mul, sub_zero] at s2
  linear_combination (-1 : ℂ) * s1 - s2

lemma norm_one_sub_le {M y : ℝ} (hM : 0 < M) (hy : y ∈ Ioc 0 M) :
    ‖(1 - (y : ℂ) / M)‖ ≤ 1 := by
  have e : (1 - (y : ℂ) / M) = ((1 - y / M : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 : 0 < y / M := div_pos hy.1 hM
  have h2 : y / M ≤ 1 := (div_le_one hM).mpr hy.2
  constructor <;> linarith

lemma norm_ofReal_cpow_eq {y : ℝ} (hy : 0 < y) (c : ℂ) {r : ℝ} (hr : c.re = r) :
    ‖(y : ℂ) ^ c‖ = y ^ r := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, hr]

lemma A2_bound_left {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : z.re = 0) {y : ℝ} (hy : y ∈ Ioc 0 M) :
    ‖A2 M (2 - 2 * z) y‖ ≤ 19 * ‖1 + z‖ ^ 2 := by
  set c := 2 - 2 * z with hc
  have hp : ‖(y : ℂ) ^ (c - 1 - 1)‖ = 1 := by
    rw [norm_ofReal_cpow_eq hy.1 _ (r := 0)]; · simp
    simp [hc, hz]; norm_num
  have hq : ‖(y : ℂ) ^ (c - 1)‖ = y := by
    rw [norm_ofReal_cpow_eq hy.1 _ (r := 1)]; · simp
    simp [hc, hz]; norm_num
  have hr : ‖(y : ℂ) ^ c‖ = y ^ 2 := by
    rw [norm_ofReal_cpow_eq hy.1 _ (r := 2)]; · norm_cast
    simp [hc, hz]
  have hu := norm_one_sub_le hM hy
  have hu0 : 0 ≤ ‖(1 - (y : ℂ) / M)‖ := norm_nonneg _
  have h2M : ‖(2 / (M : ℂ))‖ = 2 / M := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]; simp
  have h2M2 : ‖(2 / (M : ℂ) ^ 2)‖ = 2 / M ^ 2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]; simp
  have hcn : ‖c‖ ≤ 2 + 2 * ‖z‖ := by
    rw [hc]; calc ‖2 - 2 * z‖ ≤ ‖(2:ℂ)‖ + ‖2 * z‖ := norm_sub_le _ _
      _ = 2 + 2 * ‖z‖ := by simp
  have hc1n : ‖c - 1‖ ≤ 1 + 2 * ‖z‖ := by
    rw [hc]; calc ‖2 - 2 * z - 1‖ = ‖(1:ℂ) - 2 * z‖ := by ring_nf
      _ ≤ ‖(1:ℂ)‖ + ‖2 * z‖ := norm_sub_le _ _
      _ = 1 + 2 * ‖z‖ := by simp
  have hyM1 : y * (2 / M) ≤ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hM]; nlinarith [hy.2]
  have hyM2 : y ^ 2 * (2 / M ^ 2) ≤ 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hy.2, hy.1]
  have hz2 : ‖1 + z‖ ^ 2 = 1 + ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, hz]
  rw [hz2]
  have hzn := norm_nonneg z
  calc ‖A2 M c y‖ ≤ ‖c * ((c - 1) * (y : ℂ) ^ (c - 1 - 1)) * (1 - (y : ℂ) / M) ^ 2‖
        + ‖2 * (c * (y : ℂ) ^ (c - 1)) * (-(2 / (M : ℂ)) * (1 - (y : ℂ) / M))‖
        + ‖(y : ℂ) ^ c * (2 / (M : ℂ) ^ 2)‖ := norm_add₃_le
    _ = ‖c‖ * ‖c - 1‖ * ‖(1 - (y : ℂ) / M)‖ ^ 2
        + 2 * ‖c‖ * (y * (2 / M) * ‖(1 - (y : ℂ) / M)‖) + y ^ 2 * (2 / M ^ 2) := by
          simp only [norm_mul, norm_pow, norm_neg, hp, hq, hr, h2M, h2M2]
          simp; ring
    _ ≤ ‖c‖ * ‖c - 1‖ * 1 + 2 * ‖c‖ * (2 * 1) + 2 := by
          gcongr
          · nlinarith
    _ ≤ 19 * (1 + ‖z‖ ^ 2) := by
          have h1 : ‖c‖ * ‖c - 1‖ ≤ (2 + 2 * ‖z‖) * (1 + 2 * ‖z‖) :=
            mul_le_mul hcn hc1n (norm_nonneg _) (by positivity)
          nlinarith

lemma A2_bound_half {M : ℝ} (hM : 0 < M) {y : ℝ} (hy : y ∈ Ioc 0 M) :
    ‖A2 M 1 y‖ ≤ 6 / M := by
  have hu := norm_one_sub_le hM hy
  have hu0 : 0 ≤ ‖(1 - (y : ℂ) / M)‖ := norm_nonneg _
  have h2M : ‖(2 / (M : ℂ))‖ = 2 / M := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]; simp
  have h2M2 : ‖(2 / (M : ℂ) ^ 2)‖ = 2 / M ^ 2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]; simp
  have e : A2 M 1 y = 2 * (-(2 / (M : ℂ)) * (1 - (y : ℂ) / M)) + (y : ℂ) * (2 / (M : ℂ) ^ 2) := by
    simp [A2]
  rw [e]
  have hyM : y * (2 / M ^ 2) ≤ 2 / M := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hM]; nlinarith [hy.2, hy.1]
  calc _ ≤ ‖2 * (-(2 / (M : ℂ)) * (1 - (y : ℂ) / M))‖ + ‖(y : ℂ) * (2 / (M : ℂ) ^ 2)‖ :=
        norm_add_le _ _
    _ = 2 * (2 / M * ‖(1 - (y : ℂ) / M)‖) + y * (2 / M ^ 2) := by
        simp only [norm_mul, norm_neg, h2M, h2M2, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hy.1]; simp
    _ ≤ 2 * (2 / M * 1) + 2 / M := by gcongr
    _ = 6 / M := by ring

lemma A1_zero_left (M : ℝ) {z : ℂ} (hz : z.re = 0) : A1 M (2 - 2 * z) 0 = 0 := by
  have h1 : (2 - 2 * z - 1) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hz] at this; norm_num at this
  have h2 : (2 - 2 * z) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hz] at this
  simp [A1, zero_cpow h1, zero_cpow h2]

lemma A1_zero_half (M : ℝ) : A1 M 1 0 = 1 := by
  simp [A1]

lemma conv_bound {M : ℝ} (hM : 0 < M) {k : ℝ → ℂ} {S : ℝ} (hS : ∀ y ∈ Ioc 0 M, ‖k y‖ ≤ S)
    {ψ : ℝ → ℂ} (hψc : Continuous ψ) (hψi : Integrable ψ) (x : ℝ) :
    ‖∫ y in (0)..M, k y * ψ (x - y)‖ ≤ S * ∫ u, ‖ψ u‖ := by
  have hS0 : 0 ≤ S := le_trans (norm_nonneg _) (hS M ⟨hM, le_rfl⟩)
  have hint : Integrable (fun y => ‖ψ (x - y)‖) :=
    ((integrable_comp_sub_left ψ x).mpr hψi).norm
  calc ‖∫ y in (0)..M, k y * ψ (x - y)‖ ≤ ∫ y in (0)..M, S * ‖ψ (x - y)‖ := by
        apply intervalIntegral.norm_integral_le_of_norm_le hM.le
        · exact Eventually.of_forall fun y hy => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hS y hy) (norm_nonneg _)
        · exact (continuous_const.mul (hψc.comp (continuous_const.sub continuous_id)).norm
            ).intervalIntegrable _ _
    _ = S * ∫ y in Ioc 0 M, ‖ψ (x - y)‖ := by
        rw [intervalIntegral.integral_of_le hM.le, integral_const_mul]
    _ ≤ S * ∫ y, ‖ψ (x - y)‖ := by
        apply mul_le_mul_of_nonneg_left _ hS0
        exact setIntegral_le_integral hint (Eventually.of_forall fun _ => norm_nonneg _)
    _ = S * ∫ u, ‖ψ u‖ := by
        rw [integral_sub_left_eq_self (fun u => ‖ψ u‖) volume x]

lemma pair_bound (f : LOne) {k : ℝ → ℂ} {S : ℝ} (hS : ∀ x, ‖k x‖ ≤ S) :
    ‖∫ x, f x * k x‖ ≤ S * ‖f‖ := by
  have hf : Integrable (fun x => f x) := L1.integrable_coeFn f
  calc ‖∫ x, f x * k x‖ ≤ ∫ x, ‖f x‖ * S := by
        apply norm_integral_le_of_norm_le (hf.norm.mul_const S)
        exact Eventually.of_forall fun x => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hS x) (norm_nonneg _)
    _ = S * ‖f‖ := by
        rw [integral_mul_const, L1.norm_eq_integral_norm, mul_comm]

lemma exists_pair {k : ℝ → ℂ} (hk : Continuous k) {S : ℝ} (hS : ∀ x, ‖k x‖ ≤ S) :
    ∃ L : LOne →L[ℂ] ℂ, ∀ f : LOne, L f = ∫ x, f x * k x := by
  have hint : ∀ f : LOne, Integrable (fun x => f x * k x) := fun f =>
    (L1.integrable_coeFn f).mul_bdd hk.aestronglyMeasurable (Eventually.of_forall hS)
  let L0 : LOne →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f x * k x
      map_add' := by
        intro f g
        rw [← integral_add (hint f) (hint g)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := by
        intro a f
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul a f] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  refine ⟨L0.mkContinuous S (fun f => pair_bound f hS), fun f => rfl⟩

lemma measurable_A0 (M : ℝ) (c : ℂ) : Measurable (A0 M c) := by
  unfold A0; fun_prop

lemma measurable_A2 (M : ℝ) (c : ℂ) : Measurable (A2 M c) := by
  unfold A2; fun_prop

lemma cpow_norm_le {M : ℝ} {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) {y : ℝ} (hy : y ∈ Ioc 0 M) :
    ‖(y : ℂ) ^ (2 - 2 * z)‖ ≤ 1 + M ^ 2 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy.1]
  have hre : (2 - 2 * z).re = 2 - 2 * z.re := by simp
  rw [hre]
  rcases le_total y 1 with h | h
  · have := Real.rpow_le_one hy.1.le h (by linarith : (0:ℝ) ≤ 2 - 2 * z.re)
    nlinarith
  · have h1 : y ^ (2 - 2 * z.re) ≤ y ^ (2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h (by linarith)
    have h2 : y ^ (2:ℝ) = y ^ 2 := by norm_cast
    have h3 : y ^ 2 ≤ M ^ 2 := by nlinarith [hy.2, hy.1]
    rw [h2] at h1
    nlinarith

noncomputable def Ak (M : ℝ) (z : ℂ) : ℝ → ℂ := (Ioc 0 M).indicator (A0 M (2 - 2 * z))

lemma Ak_norm_le {M : ℝ} (hM : 0 < M) {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) (y : ℝ) :
    ‖Ak M z y‖ ≤ 1 + M ^ 2 := by
  unfold Ak
  by_cases hy : y ∈ Ioc 0 M
  · rw [indicator_of_mem hy, A0, norm_mul, norm_pow]
    have := cpow_norm_le hz0 hz1 hy
    have hu := norm_one_sub_le hM hy
    have : ‖(1 - (y : ℂ) / M)‖ ^ 2 ≤ 1 := by
      have := norm_nonneg (1 - (y : ℂ) / M); nlinarith
    calc _ ≤ (1 + M ^ 2) * 1 := by gcongr
      _ = _ := by ring
  · rw [indicator_of_notMem hy]; simp; positivity

lemma Ak_norm_le_right {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : z.re = 1) (y : ℝ) :
    ‖Ak M z y‖ ≤ 1 := by
  unfold Ak
  by_cases hy : y ∈ Ioc 0 M
  · rw [indicator_of_mem hy, A0, norm_mul, norm_pow]
    rw [norm_ofReal_cpow_eq hy.1 _ (r := 0) (by simp [hz])]
    have hu := norm_one_sub_le hM hy
    have := norm_nonneg (1 - (y : ℂ) / M)
    simp; nlinarith
  · rw [indicator_of_notMem hy]; simp

lemma measurable_Ak (M : ℝ) (z : ℂ) : Measurable (Ak M z) :=
  (measurable_A0 M _).indicator measurableSet_Ioc

lemma integrable_Ak {M : ℝ} (hM : 0 < M) {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) :
    Integrable (Ak M z) := by
  unfold Ak
  rw [integrable_indicator_iff measurableSet_Ioc]
  refine Measure.integrableOn_of_bounded (M := 1 + M ^ 2) (by simp) (measurable_A0 M _).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_
  have := Ak_norm_le hM hz0 hz1 y
  unfold Ak at this; rwa [indicator_of_mem hy] at this

lemma fubini_pair {k : ℝ → ℂ} (hk : Integrable k) {φ : ℝ → ℂ} (hφ : Continuous φ) {S : ℝ}
    (hS : ∀ x, ‖φ x‖ ≤ S) (f : LOne) :
    ∫ y, k y * ∫ x, f x * φ (x - y) = ∫ x, f x * ∫ y, k y * φ (x - y) := by
  have hf : Integrable (fun x => f x) := L1.integrable_coeFn f
  have hint : Integrable (Function.uncurry fun y x => k y * (f x * φ (x - y)))
      (volume.prod volume) := by
    refine Integrable.mono' (hk.norm.mul_prod (hf.norm.const_mul S)) ?_ ?_
    · refine (hk.aestronglyMeasurable.comp_fst).mul ?_
      refine (hf.aestronglyMeasurable.comp_snd).mul ?_
      exact (hφ.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
    · refine Eventually.of_forall fun p => ?_
      simp only [Function.uncurry, norm_mul]
      have := hS (p.2 - p.1)
      have := norm_nonneg (k p.1); have := norm_nonneg (f p.2)
      calc ‖k p.1‖ * (‖f p.2‖ * ‖φ (p.2 - p.1)‖) ≤ ‖k p.1‖ * (‖f p.2‖ * S) := by gcongr
        _ = ‖k p.1‖ * (S * ‖f p.2‖) := by ring
  calc ∫ y, k y * ∫ x, f x * φ (x - y) = ∫ y, ∫ x, k y * (f x * φ (x - y)) := by
        congr 1; funext y; rw [integral_const_mul]
    _ = ∫ x, ∫ y, k y * (f x * φ (x - y)) := integral_integral_swap hint
    _ = ∫ x, f x * ∫ y, k y * φ (x - y) := by
        congr 1; funext x; rw [← integral_const_mul]; congr 1; funext y; ring

lemma Ak_integral_eq {M : ℝ} (hM : 0 < M) (z : ℂ) (g : ℝ → ℂ) :
    ∫ y, Ak M z y * g y = ∫ y in (0)..M, A0 M (2 - 2 * z) y * g y := by
  rw [intervalIntegral.integral_of_le hM.le, ← integral_indicator measurableSet_Ioc]
  congr 1; funext y
  unfold Ak; rw [Set.indicator_mul_left]

lemma intervalIntegrable_A2 {M : ℝ} (hM : 0 < M) {c : ℂ} {S : ℝ}
    (hS : ∀ y ∈ Ioc 0 M, ‖A2 M c y‖ ≤ S) : IntervalIntegrable (A2 M c) volume 0 M := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hM.le]
  exact Measure.integrableOn_of_bounded (M := S) (by simp)
    (measurable_A2 M c).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc hS)

lemma K_left {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : z.re = 0) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (x : ℝ) :
    ‖∫ y, Ak M z y * deriv (deriv ψ) (x - y)‖ ≤ 19 * ‖1 + z‖ ^ 2 * ∫ u, ‖ψ u‖ := by
  rw [Ak_integral_eq hM]
  have hb : ∀ y ∈ Ioc 0 M, ‖A2 M (2 - 2 * z) y‖ ≤ 19 * ‖1 + z‖ ^ 2 :=
    fun y hy => A2_bound_left hM hz hy
  rw [ibp hM (by simp [hz]) (Or.inr (by simp [hz])) (intervalIntegrable_A2 hM hb) hψ x,
    A1_zero_left M hz, zero_mul, zero_add]
  exact conv_bound hM hb hψ.continuous (hψ.continuous.integrable_of_hasCompactSupport hψc) x

lemma K_half {M : ℝ} (hM : 0 < M) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (x : ℝ) :
    ∃ J : ℂ, ∫ y, Ak M (1 / 2) y * deriv (deriv ψ) (x - y) = ψ x + J ∧
      ‖J‖ ≤ 6 / M * ∫ u, ‖ψ u‖ := by
  rw [Ak_integral_eq hM]
  have e : (2 - 2 * (1 / 2 : ℂ)) = 1 := by norm_num
  rw [e]
  have hb : ∀ y ∈ Ioc 0 M, ‖A2 M 1 y‖ ≤ 6 / M := fun y hy => A2_bound_half hM hy
  rw [ibp hM (by simp) (Or.inl (by simp)) (intervalIntegrable_A2 hM hb) hψ x,
    A1_zero_half M, one_mul]
  exact ⟨_, rfl, conv_bound hM hb hψ.continuous (hψ.continuous.integrable_of_hasCompactSupport hψc) x⟩

lemma hasCompactSupport_Ak (M : ℝ) (z : ℂ) : HasCompactSupport (Ak M z) := by
  apply HasCompactSupport.intro (K := Icc 0 M) isCompact_Icc
  intro y hy
  unfold Ak
  exact indicator_of_notMem (fun h => hy (Ioc_subset_Icc_self h)) _

lemma K_right {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : z.re = 1) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ Φ : ℝ → ℂ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
      (∀ x, deriv (deriv Φ) x = ∫ y, Ak M z y * deriv (deriv ψ) (x - y)) ∧
      ∀ x, ‖Φ x‖ ≤ ∫ u, ‖ψ u‖ := by
  have hloc : LocallyIntegrable (Ak M z) volume :=
    (integrable_Ak hM (by linarith) hz.le).locallyIntegrable
  obtain ⟨hd0, hd1⟩ := contDiff_infty_iff_deriv.mp hψ
  have hd : ∀ (g : ℝ → ℂ), ContDiff ℝ ∞ g → HasCompactSupport g →
      deriv (Ak M z ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g)
        = Ak M z ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] deriv g := by
    intro g hg hgc
    funext x
    exact (HasCompactSupport.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hloc hgc
      (hg.of_le (by exact_mod_cast le_top)) x).deriv
  refine ⟨Ak M z ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] ψ, ?_, ?_, ?_, ?_⟩
  · exact HasCompactSupport.contDiff_convolution_right (n := ⊤) (ContinuousLinearMap.mul ℝ ℂ) hψc hloc hψ
  · exact (hasCompactSupport_Ak M z).convolution _ hψc
  · intro x
    rw [hd ψ hψ hψc, hd _ hd1 hψc.deriv]
    rfl
  · intro x
    have hint : Integrable (fun y => ‖ψ (x - y)‖) :=
      ((integrable_comp_sub_left ψ x).mpr (hψ.continuous.integrable_of_hasCompactSupport hψc)).norm
    calc ‖(Ak M z ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] ψ) x‖
        = ‖∫ y, Ak M z y * ψ (x - y)‖ := rfl
      _ ≤ ∫ y, ‖ψ (x - y)‖ := by
        apply norm_integral_le_of_norm_le hint
        exact Eventually.of_forall fun y => by
          rw [norm_mul]
          have := Ak_norm_le_right hM hz y
          have := norm_nonneg (ψ (x - y))
          nlinarith
      _ = ∫ u, ‖ψ u‖ := integral_sub_left_eq_self (fun u => ‖ψ u‖) volume x


lemma exists_family {q : ℝ → ℂ} (hqc : Continuous q) {S : ℝ} (hS : ∀ x, ‖q x‖ ≤ S)
    {K : NNReal} (hL : LipschitzWith K q) :
    ∃ L : ℝ → (LOne →L[ℂ] ℂ), Continuous L ∧ (∀ y, ‖L y‖ ≤ S) ∧
      ∀ y f, L y f = ∫ x, f x * q (x - y) := by
  have hS0 : 0 ≤ S := le_trans (norm_nonneg _) (hS 0)
  have h := fun y : ℝ => exists_pair (k := fun x => q (x - y))
    (hqc.comp (continuous_id.sub continuous_const)) (fun x => hS (x - y))
  choose L hL' using h
  refine ⟨L, ?_, ?_, hL'⟩
  · apply LipschitzWith.continuous (K := K)
    apply LipschitzWith.of_dist_le_mul
    intro y y'
    rw [dist_eq_norm, dist_eq_norm]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro f
    have hf : Integrable (fun x => f x) := L1.integrable_coeFn f
    have hi : ∀ y, Integrable (fun x => f x * q (x - y)) := fun y =>
      hf.mul_bdd (hqc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun x => hS (x - y))
    rw [ContinuousLinearMap.sub_apply, hL', hL', ← integral_sub (hi y) (hi y')]
    have := pair_bound f (k := fun x => q (x - y) - q (x - y')) (S := K * ‖y - y'‖) (fun x => by
      have := hL.dist_le_mul (x - y) (x - y')
      rw [dist_eq_norm, dist_eq_norm] at this
      simpa [sub_sub_sub_cancel_left, norm_sub_rev] using this)
    simp only [mul_sub] at this
    linarith
  · intro y
    apply ContinuousLinearMap.opNorm_le_bound _ hS0
    intro f; rw [hL']; exact pair_bound f (fun x => hS (x - y))


lemma log_rpow_bound {M y t τ : ℝ} (hy : y ∈ Ioc 0 M) (hτ : 0 < τ) (ht1 : τ ≤ t) (ht2 : t ≤ 2) :
    |Real.log y| * y ^ t ≤ 1 / τ + M ^ 3 := by
  have hM : 0 < M := lt_of_lt_of_le hy.1 hy.2
  rcases le_or_gt y 1 with h | h
  · have h1 : y ^ t ≤ y ^ τ := Real.rpow_le_rpow_of_exponent_ge hy.1 h ht1
    have h2 := Real.abs_log_mul_self_rpow_lt y τ hy.1 h hτ
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hy.1.le _)] at h2
    have : |Real.log y| * y ^ t ≤ |Real.log y| * y ^ τ :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have : 0 ≤ M ^ 3 := by positivity
    linarith
  · have h1 : y ^ t ≤ y ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le h.le ht2
    have h2 : y ^ (2:ℝ) = y ^ 2 := by norm_cast
    have hl : |Real.log y| ≤ y := by
      rw [abs_of_nonneg (Real.log_nonneg h.le)]
      have := Real.log_le_sub_one_of_pos hy.1; linarith
    have hy2 : 0 ≤ y ^ t := Real.rpow_nonneg hy.1.le _
    have : |Real.log y| * y ^ t ≤ y * y ^ 2 := by
      rw [← h2]; exact mul_le_mul hl h1 hy2 hy.1.le
    have : y * y ^ 2 ≤ M ^ 3 := by
      have := pow_le_pow_left₀ hy.1.le hy.2 3; nlinarith
    have : 0 < 1 / τ := by positivity
    linarith

noncomputable def Lam (M : ℝ) (L : ℝ → (LOne →L[ℂ] ℂ)) (z : ℂ) : LOne →L[ℂ] ℂ :=
  ∫ y in Ioc 0 M, A0 M (2 - 2 * z) y • L y

lemma A0_norm_le {M : ℝ} (hM : 0 < M) {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) {y : ℝ}
    (hy : y ∈ Ioc 0 M) : ‖A0 M (2 - 2 * z) y‖ ≤ 1 + M ^ 2 := by
  have := Ak_norm_le hM hz0 hz1 y
  unfold Ak at this; rwa [indicator_of_mem hy] at this

lemma Lam_integrable {M : ℝ} (hM : 0 < M) {L : ℝ → (LOne →L[ℂ] ℂ)} (hLc : Continuous L)
    {S : ℝ} (hLS : ∀ y, ‖L y‖ ≤ S) {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) :
    Integrable (fun y => A0 M (2 - 2 * z) y • L y) (volume.restrict (Ioc 0 M)) := by
  refine Measure.integrableOn_of_bounded (M := (1 + M ^ 2) * S) (by simp)
    ((measurable_A0 M _).aestronglyMeasurable.smul hLc.aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_
  rw [norm_smul]
  exact mul_le_mul (A0_norm_le hM hz0 hz1 hy) (hLS y) (norm_nonneg _) (by positivity)

lemma Lam_apply {M : ℝ} (hM : 0 < M) {L : ℝ → (LOne →L[ℂ] ℂ)} (hLc : Continuous L)
    {S : ℝ} (hLS : ∀ y, ‖L y‖ ≤ S) {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) (f : LOne) :
    Lam M L z f = ∫ y in Ioc 0 M, A0 M (2 - 2 * z) y * L y f := by
  unfold Lam
  rw [ContinuousLinearMap.integral_apply (Lam_integrable hM hLc hLS hz0 hz1)]
  rfl

lemma Lam_norm_le {M : ℝ} (hM : 0 < M) {L : ℝ → (LOne →L[ℂ] ℂ)}
    {S : ℝ} (hLS : ∀ y, ‖L y‖ ≤ S) {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) :
    ‖Lam M L z‖ ≤ (1 + M ^ 2) * S * M := by
  have hS0 : 0 ≤ S := le_trans (norm_nonneg _) (hLS 0)
  unfold Lam
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 M)
    (f := fun y => A0 M (2 - 2 * z) y • L y) (C := (1 + M ^ 2) * S) (by simp) (fun y hy => by
      rw [norm_smul]
      exact mul_le_mul (A0_norm_le hM hz0 hz1 hy) (hLS y) (norm_nonneg _) (by positivity))
  simpa [Real.volume_real_Ioc, hM.le] using this

lemma continuous_cpow_param {y : ℝ} (hy : 0 < y) : Continuous (fun z : ℂ => (y : ℂ) ^ (2 - 2 * z)) := by
  have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  exact Continuous.const_cpow (by fun_prop) (Or.inl this)

lemma Lam_continuousOn {M : ℝ} (hM : 0 < M) {L : ℝ → (LOne →L[ℂ] ℂ)} (hLc : Continuous L)
    {S : ℝ} (hLS : ∀ y, ‖L y‖ ≤ S) :
    ContinuousOn (Lam M L) (re ⁻¹' Icc 0 1) := by
  unfold Lam
  apply continuousOn_of_dominated (bound := fun _ => (1 + M ^ 2) * S)
  · intro z _
    exact (measurable_A0 M _).aestronglyMeasurable.smul hLc.aestronglyMeasurable
  · intro z hz
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_
    rw [norm_smul]
    have hS0 : 0 ≤ S := le_trans (norm_nonneg _) (hLS 0)
    exact mul_le_mul (A0_norm_le hM hz.1 hz.2 hy) (hLS y) (norm_nonneg _) (by positivity)
  · exact integrable_const _
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => ?_
    apply Continuous.continuousOn
    unfold A0
    have := continuous_cpow_param hy.1
    fun_prop


lemma hasDerivAt_A0_param (M : ℝ) {y : ℝ} (hy : 0 < y) (z : ℂ) :
    HasDerivAt (fun z : ℂ => A0 M (2 - 2 * z) y)
      (-2 * Complex.log y * A0 M (2 - 2 * z) y) z := by
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h1 : HasDerivAt (fun z : ℂ => 2 - 2 * z) (-2) z := by
    simpa using ((hasDerivAt_id z).const_mul (2:ℂ)).const_sub (2:ℂ)
  have h2 := (h1.const_cpow (c := (y : ℂ)) (Or.inl hy')).mul_const ((1 - (y : ℂ) / M) ^ 2)
  unfold A0
  refine h2.congr_deriv ?_
  ring

lemma norm_dA0_le {M : ℝ} (hM : 0 < M) {z : ℂ} {τ : ℝ} (hτ : 0 < τ) (ht1 : τ ≤ 2 - 2 * z.re)
    (ht2 : 2 - 2 * z.re ≤ 2) {y : ℝ} (hy : y ∈ Ioc 0 M) :
    ‖-2 * Complex.log y * A0 M (2 - 2 * z) y‖ ≤ 2 * (1 / τ + M ^ 3) := by
  have hu := norm_one_sub_le hM hy
  have hu0 := norm_nonneg (1 - (y : ℂ) / M)
  have hre : (2 - 2 * z).re = 2 - 2 * z.re := by simp
  have hlog : ‖Complex.log (y : ℂ)‖ = |Real.log y| := by
    rw [← Complex.ofReal_log hy.1.le, Complex.norm_real, Real.norm_eq_abs]
  have hb := log_rpow_bound hy hτ ht1 ht2
  unfold A0
  rw [norm_mul, norm_mul, norm_mul, norm_pow, hlog, Complex.norm_cpow_eq_rpow_re_of_pos hy.1, hre]
  have : ‖(1 - (y : ℂ) / M)‖ ^ 2 ≤ 1 := by nlinarith
  have h0 : 0 ≤ |Real.log y| * y ^ (2 - 2 * z.re) :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hy.1.le _)
  calc ‖(-2 : ℂ)‖ * |Real.log y| * (y ^ (2 - 2 * z.re) * ‖(1 - (y : ℂ) / M)‖ ^ 2)
      = 2 * (|Real.log y| * y ^ (2 - 2 * z.re)) * ‖(1 - (y : ℂ) / M)‖ ^ 2 := by
        simp; ring
    _ ≤ 2 * (|Real.log y| * y ^ (2 - 2 * z.re)) * 1 := by gcongr
    _ ≤ 2 * (1 / τ + M ^ 3) := by linarith

lemma Lam_differentiableOn {M : ℝ} (hM : 0 < M) {L : ℝ → (LOne →L[ℂ] ℂ)} (hLc : Continuous L)
    {S : ℝ} (hLS : ∀ y, ‖L y‖ ≤ S) :
    DifferentiableOn ℂ (Lam M L) (re ⁻¹' Ioo 0 1) := by
  have hS0 : 0 ≤ S := le_trans (norm_nonneg _) (hLS 0)
  intro z0 hz0
  have hσ0 : 0 < z0.re := hz0.1
  have hσ1 : z0.re < 1 := hz0.2
  set τ := 1 - z0.re with hτdef
  have hτ : 0 < τ := by linarith
  set s := re ⁻¹' Ioo (0:ℝ) ((1 + z0.re) / 2) with hs
  have hsn : s ∈ 𝓝 z0 := (isOpen_Ioo.preimage continuous_re).mem_nhds ⟨hσ0, by linarith⟩
  apply DifferentiableAt.differentiableWithinAt
  unfold Lam
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc 0 M))
    (F := fun z y => A0 M (2 - 2 * z) y • L y)
    (F' := fun z y => (-2 * Complex.log y * A0 M (2 - 2 * z) y) • L y)
    (x₀ := z0) (bound := fun _ => 2 * (1 / τ + M ^ 3) * S) hsn
    (Eventually.of_forall fun z =>
      (measurable_A0 M _).aestronglyMeasurable.smul hLc.aestronglyMeasurable)
    (Lam_integrable hM hLc hLS hσ0.le hσ1.le)
    (by
      have hm : Measurable (fun y : ℝ => -2 * Complex.log y * A0 M (2 - 2 * z0) y) := by
        have := measurable_A0 M (2 - 2 * z0)
        fun_prop
      exact hm.aestronglyMeasurable.smul hLc.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy z hz => by
      rw [norm_smul]
      have hz' : z.re ∈ Ioo (0:ℝ) ((1 + z0.re) / 2) := hz
      exact mul_le_mul (norm_dA0_le hM hτ (by linarith [hz'.2]) (by linarith [hz'.1]) hy)
        (hLS y) (norm_nonneg _) (by positivity))
    (integrable_const _)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy z _ =>
      (hasDerivAt_A0_param M hy.1 z).smul_const (L y))
  exact key.2.differentiableAt


lemma Lam_eq {M : ℝ} (hM : 0 < M) {q : ℝ → ℂ} (hqc : Continuous q) {S : ℝ}
    (hS : ∀ x, ‖q x‖ ≤ S) {L : ℝ → (LOne →L[ℂ] ℂ)} (hLc : Continuous L)
    (hLS : ∀ y, ‖L y‖ ≤ S) (hLf : ∀ y f, L y f = ∫ x, f x * q (x - y))
    {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) (f : LOne) :
    Lam M L z f = ∫ x, f x * ∫ y, Ak M z y * q (x - y) := by
  rw [Lam_apply hM hLc hLS hz0 hz1, ← fubini_pair (integrable_Ak hM hz0 hz1) hqc hS f,
    ← integral_indicator measurableSet_Ioc]
  congr 1; funext y
  simp only [hLf]
  unfold Ak; rw [Set.indicator_mul_left]

lemma one_add_norm_ge {z : ℂ} (hz : 0 ≤ z.re) : 1 ≤ ‖1 + z‖ := by
  have := Complex.re_le_norm (1 + z)
  simp at this; linarith

lemma test_bound (F : ℂ → LOne) (g h : ℝ → LOne) (B Bs : ℝ) (hB : 0 ≤ B)
    (hFc : ContinuousOn F (re ⁻¹' Icc 0 1)) (hFd : DifferentiableOn ℂ F (re ⁻¹' Ioo 0 1))
    (hBs : ∀ z ∈ re ⁻¹' Icc (0:ℝ) 1, ‖F z‖ ≤ Bs)
    (hyp : ∀ t : ℝ, IsWeakDerivative (F (1 + (t : ℂ) * I)) (g t) ∧ IsWeakDerivative (g t) (h t) ∧
      ‖F ((t : ℂ) * I)‖ ≤ B ∧ ‖F (1 + (t : ℂ) * I)‖ + ‖g t‖ + ‖h t‖ ≤ B)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {M : ℝ} (hM : 0 < M) :
    ‖∫ x, F (1 / 2) x * ψ x‖ ≤ 171 / 4 * B * (∫ u, ‖ψ u‖) + 6 / M * (∫ u, ‖ψ u‖) * ‖F (1 / 2)‖ := by
  set Iψ := ∫ u, ‖ψ u‖ with hIψ
  have hI0 : 0 ≤ Iψ := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨_, hd1⟩ := contDiff_infty_iff_deriv.mp hψ
  obtain ⟨_, hd2⟩ := contDiff_infty_iff_deriv.mp hd1
  set q := deriv (deriv ψ) with hqdef
  have hqcs : HasCompactSupport q := hψc.deriv.deriv
  have hqc : Continuous q := hd2.continuous
  obtain ⟨S, hS⟩ := hqcs.exists_bound_of_continuous hqc
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hqcs hd2 (by simp)
  obtain ⟨L, hLc, hLS, hLf⟩ := exists_family hqc hS hK
  have hS0 : 0 ≤ S := le_trans (norm_nonneg _) (hS 0)
  -- the analytic function
  set G : ℂ → ℂ := fun z => Lam M L z (F z) / (1 + z) ^ 2 with hG
  have hne : ∀ z ∈ re ⁻¹' Icc (0:ℝ) 1, (1 + z) ^ 2 ≠ 0 := fun z hz =>
    pow_ne_zero _ (norm_pos_iff.mp (lt_of_lt_of_le one_pos (one_add_norm_ge hz.1)))
  have hcl : closure (re ⁻¹' Ioo (0:ℝ) 1) = re ⁻¹' Icc 0 1 := by
    rw [Complex.closure_preimage_re, closure_Ioo zero_ne_one]
  have hdiff : DiffContOnCl ℂ G (re ⁻¹' Ioo 0 1) := by
    refine ⟨?_, ?_⟩
    · refine ((Lam_differentiableOn hM hLc hLS).clm_apply hFd).div (by fun_prop) ?_
      exact fun z hz => hne z (Ioo_subset_Icc_self hz)
    · rw [hcl]
      refine ((Lam_continuousOn hM hLc hLS).clm_apply hFc).div (by fun_prop) hne
  have hval : ∀ z ∈ re ⁻¹' Icc (0:ℝ) 1, Lam M L z (F z) = ∫ x, F z x * ∫ y, Ak M z y * q (x - y) :=
    fun z hz => Lam_eq hM hqc hS hLc hLS hLf hz.1 hz.2 (F z)
  have hdivle : ∀ z ∈ re ⁻¹' Icc (0:ℝ) 1, ∀ C : ℝ, ‖Lam M L z (F z)‖ ≤ C * ‖1 + z‖ ^ 2 →
      ‖G z‖ ≤ C := by
    intro z hz C hC
    have h1 := one_add_norm_ge hz.1
    simp only [hG, norm_div, norm_pow]
    rw [div_le_iff₀ (by positivity)]; exact hC
  have hPL := PhragmenLindelof.vertical_strip (a := 0) (b := 1) (C := 19 * B * Iψ) (z := 1 / 2) hdiff
    ⟨0, by simp [Real.pi_pos], 0, by
      apply Asymptotics.IsBigO.of_bound ((1 + M ^ 2) * S * M * Bs)
      apply Filter.eventually_inf_principal.mpr
      refine Eventually.of_forall fun z hz => ?_
      have hz' : z ∈ re ⁻¹' Icc (0:ℝ) 1 := Ioo_subset_Icc_self hz
      simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
      have h1 := one_add_norm_ge hz'.1
      have hBs0 : 0 ≤ Bs := le_trans (norm_nonneg _) (hBs z hz')
      apply hdivle z hz'
      calc ‖Lam M L z (F z)‖ ≤ ‖Lam M L z‖ * ‖F z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((1 + M ^ 2) * S * M) * Bs :=
          mul_le_mul (Lam_norm_le hM hLS hz'.1 hz'.2) (hBs z hz') (norm_nonneg _) (by positivity)
        _ ≤ (1 + M ^ 2) * S * M * Bs * ‖1 + z‖ ^ 2 := by
          have : 1 ≤ ‖1 + z‖ ^ 2 := by nlinarith
          have : 0 ≤ (1 + M ^ 2) * S * M * Bs := by positivity
          nlinarith⟩
    (by
      intro z hz
      have hz' : z ∈ re ⁻¹' Icc (0:ℝ) 1 := by simp [hz]
      apply hdivle z hz'
      rw [hval z hz']
      have hzt : z = ((z.im : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [hz]
      have hFB : ‖F z‖ ≤ B := by rw [hzt]; exact (hyp z.im).2.2.1
      have := pair_bound (F z) (fun x => K_left hM hz hψ hψc x)
      calc _ ≤ 19 * ‖1 + z‖ ^ 2 * Iψ * ‖F z‖ := this
        _ ≤ 19 * ‖1 + z‖ ^ 2 * Iψ * B := by gcongr
        _ = 19 * B * Iψ * ‖1 + z‖ ^ 2 := by ring)
    (by
      intro z hz
      have hz' : z ∈ re ⁻¹' Icc (0:ℝ) 1 := by simp [hz]
      apply hdivle z hz'
      rw [hval z hz']
      have hzt : z = 1 + ((z.im : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [hz]
      obtain ⟨Φ, hΦ, hΦc, hΦd, hΦb⟩ := K_right hM hz hψ hψc
      obtain ⟨hw1, hw2, _, hb⟩ := hyp z.im
      rw [← hzt] at hw1 hb
      obtain ⟨_, hΦ1⟩ := contDiff_infty_iff_deriv.mp hΦ
      have e : ∫ x, F z x * ∫ y, Ak M z y * q (x - y) = ∫ x, h z.im x * Φ x := by
        simp only [hqdef, ← hΦd]
        rw [hw1 (deriv Φ) hΦ1 hΦc.deriv, hw2 Φ hΦ hΦc, neg_neg]
      rw [e]
      have hpb : ‖∫ x, h z.im x * Φ x‖ ≤ Iψ * ‖h z.im‖ := pair_bound (h z.im) hΦb
      have h1 := one_add_norm_ge hz'.1
      have : 1 ≤ ‖1 + z‖ ^ 2 := by nlinarith
      have : ‖h z.im‖ ≤ B := by linarith [norm_nonneg (F z), norm_nonneg (g z.im)]
      have : Iψ * ‖h z.im‖ ≤ Iψ * B := by gcongr
      have : 0 ≤ B * Iψ := by positivity
      nlinarith)
    (by norm_num) (by norm_num)
  have h12 : (1 / 2 : ℂ) ∈ re ⁻¹' Icc (0:ℝ) 1 := by norm_num
  have hGh : ‖Lam M L (1 / 2) (F (1 / 2))‖ ≤ 171 / 4 * B * Iψ := by
    simp only [hG, norm_div, norm_pow] at hPL
    have e : ‖(1 + 1 / 2 : ℂ)‖ = 3 / 2 := by
      rw [show (1 + 1 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; norm_num, Complex.norm_real]
      norm_num
    rw [e, div_le_iff₀ (by norm_num)] at hPL
    linarith
  rw [hval _ h12] at hGh
  set f := F (1 / 2) with hf
  set Kh : ℝ → ℂ := fun x => ∫ y, Ak M (1 / 2) y * q (x - y) with hKh
  have hJ : ∀ x, ‖Kh x - ψ x‖ ≤ 6 / M * Iψ := by
    intro x
    obtain ⟨J, hJe, hJb⟩ := K_half hM hψ hψc x
    simp only [hKh, hqdef, hJe, add_sub_cancel_left]; exact hJb
  have hKc : Continuous Kh := by
    have := hqcs.continuous_convolution_right (L := ContinuousLinearMap.mul ℝ ℂ) (μ := volume)
      (integrable_Ak hM (z := 1 / 2) (by norm_num) (by norm_num)).locallyIntegrable hqc
    exact this
  obtain ⟨Sψ, hSψ⟩ := hψc.exists_bound_of_continuous hψ.continuous
  have hfi : Integrable (fun x => f x) := L1.integrable_coeFn f
  have i1 : Integrable (fun x => f x * Kh x) := hfi.mul_bdd hKc.aestronglyMeasurable
    (c := Sψ + 6 / M * Iψ) (Eventually.of_forall fun x => by
      have := hJ x; have := hSψ x
      calc ‖Kh x‖ = ‖(Kh x - ψ x) + ψ x‖ := by ring_nf
        _ ≤ ‖Kh x - ψ x‖ + ‖ψ x‖ := norm_add_le _ _
        _ ≤ Sψ + 6 / M * Iψ := by linarith)
  have i2 : Integrable (fun x => f x * (Kh x - ψ x)) := hfi.mul_bdd
    (hKc.sub hψ.continuous).aestronglyMeasurable (Eventually.of_forall hJ)
  have e : ∫ x, f x * ψ x = (∫ x, f x * Kh x) - ∫ x, f x * (Kh x - ψ x) := by
    rw [← integral_sub i1 i2]; congr 1; funext x; ring
  rw [e]
  have := pair_bound f hJ
  have hGh' : ‖∫ x, f x * Kh x‖ ≤ 171 / 4 * B * Iψ := hGh
  have hfin := le_trans (norm_sub_le _ _) (add_le_add hGh' this)
  exact hfin


lemma test_bound' (F : ℂ → LOne) (g h : ℝ → LOne) (B Bs : ℝ) (hB : 0 ≤ B)
    (hFc : ContinuousOn F (re ⁻¹' Icc 0 1)) (hFd : DifferentiableOn ℂ F (re ⁻¹' Ioo 0 1))
    (hBs : ∀ z ∈ re ⁻¹' Icc (0:ℝ) 1, ‖F z‖ ≤ Bs)
    (hyp : ∀ t : ℝ, IsWeakDerivative (F (1 + (t : ℂ) * I)) (g t) ∧ IsWeakDerivative (g t) (h t) ∧
      ‖F ((t : ℂ) * I)‖ ≤ B ∧ ‖F (1 + (t : ℂ) * I)‖ + ‖g t‖ + ‖h t‖ ≤ B)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ‖∫ x, F (1 / 2) x * ψ x‖ ≤ 171 / 4 * B * (∫ u, ‖ψ u‖) := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  set X := (∫ u, ‖ψ u‖) * ‖F (1 / 2)‖ with hX
  have hX0 : 0 ≤ X := mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _)
  have hM : 0 < 6 * (X + 1) / ε := by positivity
  have := test_bound F g h B Bs hB hFc hFd hBs hyp hψ hψc hM
  have e : 6 / (6 * (X + 1) / ε) * (∫ u, ‖ψ u‖) * ‖F (1 / 2)‖ = ε * X / (X + 1) := by
    rw [mul_assoc, ← hX]; field_simp
  have : ε * X / (X + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  linarith

lemma conv_eq_pair (f : ℝ → ℂ) (φ : ContDiffBump (0 : ℝ)) (x0 : ℝ) :
    (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x0
      = ∫ y, f y * ((φ.normed volume (x0 - y) : ℝ) : ℂ) := by
  rw [convolution_def]
  have := integral_sub_left_eq_self (fun y => f y * ((φ.normed volume (x0 - y) : ℝ) : ℂ))
    (volume : Measure ℝ) x0
  rw [← this]
  congr 1; funext t
  simp only [ContinuousLinearMap.lsmul_apply, sub_sub_cancel, Complex.real_smul]
  ring

lemma bump_test (φ : ContDiffBump (0 : ℝ)) (x0 : ℝ) :
    ContDiff ℝ ∞ (fun y => ((φ.normed volume (x0 - y) : ℝ) : ℂ)) ∧
    HasCompactSupport (fun y => ((φ.normed volume (x0 - y) : ℝ) : ℂ)) ∧
    ∫ u, ‖((φ.normed volume (x0 - u) : ℝ) : ℂ)‖ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (φ.contDiff_normed.comp (contDiff_const.sub contDiff_id))
  · have h1 := φ.hasCompactSupport_normed (μ := volume).comp_homeomorph (Homeomorph.subLeft x0)
    have h2 := h1.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
    exact h2
  · simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed _)]
    rw [integral_sub_left_eq_self (fun u => φ.normed volume u) volume x0, φ.integral_normed]

lemma solution_aux :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : ℂ → LOne) (g h : ℝ → LOne) (B : ℝ), 0 ≤ B →
        ContinuousOn F {z : ℂ | z.re ∈ Set.Icc (0 : ℝ) 1} →
        DifferentiableOn ℂ F {z : ℂ | z.re ∈ Set.Ioo (0 : ℝ) 1} →
        Bornology.IsBounded (F '' {z : ℂ | z.re ∈ Set.Icc (0 : ℝ) 1}) →
        Continuous (fun t : ℝ => F (1 + (t : ℂ) * Complex.I)) →
        Continuous g → Continuous h →
        (∀ t : ℝ,
          let right := F (1 + (t : ℂ) * Complex.I)
          IsWeakDerivative right (g t) ∧ IsWeakDerivative (g t) (h t) ∧
            ‖F ((t : ℂ) * Complex.I)‖ ≤ B ∧ ‖right‖ + ‖g t‖ + ‖h t‖ ≤ B) →
        eLpNorm (fun x => F (1 / 2) x) ⊤ volume ≤ ENNReal.ofReal (C * B) := by
  refine ⟨171 / 4, by norm_num, ?_⟩
  intro F g h B hB hFc hFd hFb _ _ _ hyp
  obtain ⟨Bs, hBs⟩ := isBounded_iff_forall_norm_le.mp hFb
  have hBs' : ∀ z ∈ Complex.re ⁻¹' Set.Icc (0:ℝ) 1, ‖F z‖ ≤ Bs :=
    fun z hz => hBs _ (Set.mem_image_of_mem F hz)
  have hyp' := fun t => hyp t
  have key : ∀ ψ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ‖∫ x, F (1 / 2) x * ψ x‖ ≤ 171 / 4 * B * (∫ u, ‖ψ u‖) :=
    fun ψ hψ hψc => test_bound' F g h B Bs hB hFc hFd hBs' hyp' hψ hψc
  set f : ℝ → ℂ := fun x => F (1 / 2) x with hf
  have hloc : MeasureTheory.LocallyIntegrable f MeasureTheory.volume :=
    (MeasureTheory.L1.integrable_coeFn (F (1 / 2))).locallyIntegrable
  let φ : ℕ → ContDiffBump (0 : ℝ) := fun n =>
    ⟨1 / ((n : ℝ) + 1), 2 * (1 / ((n : ℝ) + 1)), by positivity, by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith⟩
  have hφ : Filter.Tendsto (fun n => (φ n).rOut) Filter.atTop (nhds 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simpa [φ] using this
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hφ
    (Filter.Eventually.of_forall fun n => le_refl _) hloc
  rw [MeasureTheory.eLpNorm_exponent_top]
  apply MeasureTheory.eLpNormEssSup_le_of_ae_bound
  filter_upwards [hae] with x0 hx0
  apply le_of_tendsto' hx0.norm
  intro n
  rw [conv_eq_pair]
  obtain ⟨h1, h2, h3⟩ := bump_test (φ n) x0
  have := key _ h1 h2
  rw [h3, mul_one] at this
  exact this

end OMA.S_mo_469464

theorem OMA.solution : type_of% @OMA.S_mo_469464.main := OMA.S_mo_469464.solution_aux
