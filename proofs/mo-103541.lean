import OMAStatements.S_mo_103541
import Mathlib

/-!
# Proof of MO 103541: Heat equation energy regularity on the circle

Testing the weak heat equation against the smooth 2π-periodic Fourier modes
q_k(x) = e^{-i k x} yields for every mode k : ℤ the Volterra equation
  c_k(t) = g_k + ∫_0^t (-k^2 c_k(τ) + f_k(τ)) dτ  (a.e. t ∈ [0, T]).
A direct Fubini identity on the triangle 0 ≤ s ≤ τ ≤ t gives the Duhamel formula
  c_k(t) = g_k e^{-k^2 t} + ∫_0^t e^{-k^2 (t - τ)} f_k(τ) dτ.
Three integrations by parts on the smooth periodic initial data g bound |g_k| ≤ M_3 / |k|^3,
while Cauchy-Schwarz plus the elementary bound x^{1-s'} e^{-x} ≤ 1 (for s' = min(s, 1) ∈ (0, 1])
yields the uniform finite-sum estimate
  ∑_{k ∈ S} (1 + k^2)^2 |c_k(t)|^2 ≤ 2 C_g + 2 (T M)^2 + 8 M^2 T^{s'} / s'
for every finite S ⊆ ℤ and t ∈ [0, T].
Approximation by continuous finite partial sums in ℓ^2(ℤ, ℂ) establishes AEStronglyMeasurable
and hence MemLp V_u ⊤ (timeMeasure T).
-/

namespace OMA_Proof_mo_103541

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

open OMA.S_mo_103541

noncomputable section

private lemma period_pos : (0 : ℝ) < period := periodPositive.out

private lemma period_ne_zero : period ≠ 0 := period_pos.ne'

/-- Smooth 2π-periodic Fourier test function q_k(x) = e^{-i k x}. -/
private def testFn (k : ℤ) (x : ℝ) : ℂ :=
  fourier (-k) (x : AddCircle period)

private lemma testFn_eq_exp (k : ℤ) (x : ℝ) :
    testFn k x = Complex.exp (-(k : ℂ) * Complex.I * (x : ℂ)) := by
  unfold testFn
  rw [fourier_coe_apply]
  congr 1
  unfold period
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private lemma norm_testFn (k : ℤ) (x : ℝ) : ‖testFn k x‖ = 1 := by
  unfold testFn
  rw [fourier_apply, Circle.norm_coe]

private lemma testFn_periodic (k : ℤ) : Function.Periodic (testFn k) period := by
  intro x
  unfold testFn
  have h : ((x + period : ℝ) : AddCircle period) = (x : AddCircle period) :=
    AddCircle.coe_add_period period x
  rw [h]

private lemma testFn_contDiff (k : ℤ) : ContDiff ℝ ∞ (testFn k) := by
  have heq : testFn k = fun x : ℝ => Complex.exp (-(k : ℂ) * Complex.I * (x : ℂ)) := by
    ext x; exact testFn_eq_exp k x
  rw [heq]
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

private lemma hasDerivAt_testFn (k : ℤ) (x : ℝ) :
    HasDerivAt (testFn k) (-(k : ℂ) * Complex.I * testFn k x) x := by
  have h := hasDerivAt_fourier_neg period k x
  have hcoef : (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (period : ℂ)) =
      -(k : ℂ) * Complex.I := by
    unfold period
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  rw [hcoef] at h
  exact h

private lemma deriv_testFn (k : ℤ) :
    deriv (testFn k) = fun x => -(k : ℂ) * Complex.I * testFn k x := by
  ext x
  exact (hasDerivAt_testFn k x).deriv

private lemma deriv_deriv_testFn (k : ℤ) :
    deriv (deriv (testFn k)) = fun x => -((k : ℂ) ^ 2) * testFn k x := by
  rw [deriv_testFn]
  ext x
  have h : HasDerivAt (fun y => -(k : ℂ) * Complex.I * testFn k y)
      (-(k : ℂ) * Complex.I * (-(k : ℂ) * Complex.I * testFn k x)) x :=
    (hasDerivAt_testFn k x).const_mul (-(k : ℂ) * Complex.I)
  rw [h.deriv]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc -(k : ℂ) * Complex.I * (-(k : ℂ) * Complex.I * testFn k x)
      = (k : ℂ) ^ 2 * Complex.I ^ 2 * testFn k x := by ring
    _ = -((k : ℂ) ^ 2) * testFn k x := by rw [hI]; ring

private lemma pairing_angular_testFn (v : CircleL1) (k : ℤ) :
    pairing (angular v) (testFn k) = coeff v k := by
  unfold pairing angular testFn coeff
  rw [fourierCoeff_eq_intervalIntegral (v : AddCircle period → ℂ) k 0, zero_add]
  simp only [smul_eq_mul]

private lemma pairing_angular_deriv_deriv_testFn (v : CircleL1) (k : ℤ) :
    pairing (angular v) (deriv (deriv (testFn k))) = -((k : ℂ) ^ 2) * coeff v k := by
  rw [← pairing_angular_testFn v k]
  unfold pairing
  rw [deriv_deriv_testFn]
  have hfun : (fun x => -((k : ℂ) ^ 2) * testFn k x * angular v x) =
      fun x => -((k : ℂ) ^ 2) * (testFn k x * angular v x) := by
    ext x; ring
  rw [hfun, intervalIntegral.integral_const_mul, Complex.real_smul, Complex.real_smul]
  ring

private lemma pairing_eq_fourierCoeffOn (g : ℝ → ℂ) (k : ℤ) :
    pairing g (testFn k) = fourierCoeffOn period_pos g k := by
  unfold pairing testFn
  rw [fourierCoeffOn_eq_integral g k period_pos]
  simp only [sub_zero, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  rw [fourier_coe_apply, fourier_coe_apply]
  simp

/-- The derivative of a periodic function is periodic. -/
private lemma periodic_deriv {h : ℝ → ℂ} (hp : Function.Periodic h period) :
    Function.Periodic (deriv h) period := by
  intro x
  have hcomp : deriv (fun y => h (y + period)) x = deriv h (x + period) := by
    simpa using (deriv_comp_add_const h period x)
  have hfun : (fun y => h (y + period)) = h := funext hp
  rw [← hcomp, hfun]

/-- Integration by parts for Fourier coefficients of smooth periodic functions. -/
private lemma norm_pairing_eq_div_norm_pairing_deriv
    {h : ℝ → ℂ} (hp : Function.Periodic h period) (hc : ContDiff ℝ ∞ h)
    (k : ℤ) (hk : k ≠ 0) :
    ‖pairing h (testFn k)‖ = ‖pairing (deriv h) (testFn k)‖ / |(k : ℝ)| := by
  rw [pairing_eq_fourierCoeffOn h k, pairing_eq_fourierCoeffOn (deriv h) k]
  have hderiv : ∀ x, x ∈ uIcc (0 : ℝ) period → HasDerivAt h (deriv h x) x := fun x _ =>
    (hc.differentiable (by simp) x).hasDerivAt
  have hcont_deriv : Continuous (deriv h) := hc.continuous_deriv (by simp)
  have hint_deriv : IntervalIntegrable (deriv h) volume 0 period :=
    hcont_deriv.intervalIntegrable 0 period
  have hstep := fourierCoeffOn_of_hasDerivAt period_pos hk hderiv hint_deriv
  have hper0 : h period - h 0 = 0 := by
    have := hp 0
    rw [zero_add] at this
    rw [this, sub_self]
  rw [hper0, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hstep
  rw [hstep]
  have hcoef : (1 : ℂ) / (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) *
      (-((period : ℂ) * fourierCoeffOn period_pos (deriv h) k)) =
      (1 / (Complex.I * (k : ℂ))) * fourierCoeffOn period_pos (deriv h) k := by
    unfold period
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    push_cast
    field_simp [hpi, hkC, Complex.I_ne_zero]
  rw [hcoef, norm_mul, one_div, norm_inv, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_intCast, inv_mul_eq_div]

/-- Uniform bound on Fourier coefficients of a bounded function on [0, period]. -/
private lemma norm_pairing_le_of_bound {h : ℝ → ℂ} {B : ℝ}
    (hb : ∀ x ∈ Icc (0 : ℝ) period, ‖h x‖ ≤ B) (k : ℤ) :
    ‖pairing h (testFn k)‖ ≤ B := by
  unfold pairing
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hle : ‖∫ x in (0 : ℝ)..period, testFn k x * h x‖ ≤ B * |period - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
    rw [uIoc_of_le period_pos.le] at hx
    rw [norm_mul, norm_testFn, one_mul]
    exact hb x ⟨hx.1.le, hx.2⟩
  rw [sub_zero, abs_of_pos period_pos] at hle
  calc (1 / period) * ‖∫ x in (0 : ℝ)..period, testFn k x * h x‖
      ≤ (1 / period) * (B * period) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = B := by field_simp [period_ne_zero]

/-- Summability of 1 / k^2 over ℤ. -/
private lemma summable_one_div_int_sq : Summable (fun k : ℤ => (1 : ℝ) / (k : ℝ) ^ 2) := by
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
    simpa using (Real.summable_one_div_nat_pow.mpr one_lt_two)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa using hnat
  · have hneg : (fun n : ℕ => (1 : ℝ) / ((-(n : ℤ) : ℤ) : ℝ) ^ 2) =
        fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 := by
      ext n; simp
    simpa [hneg] using hnat

/-- Weight formula for s = 2: weight 2 k = 1 + k^2. -/
private lemma weight_two (k : ℤ) : weight 2 k = 1 + (k : ℝ) ^ 2 := by
  unfold weight
  norm_num

private lemma weight_pos (s : ℝ) (k : ℤ) : 0 < weight s k := by
  unfold weight
  positivity

private lemma weight_ge_one {s : ℝ} (hs : 0 ≤ s) (k : ℤ) : 1 ≤ weight s k := by
  unfold weight
  exact Real.one_le_rpow (by nlinarith) (by positivity)

private lemma weight_sq (s : ℝ) (k : ℤ) : (weight s k) ^ 2 = (1 + (k : ℝ) ^ 2) ^ s := by
  unfold weight
  have hbase : 0 ≤ 1 + (k : ℝ) ^ 2 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
  congr 1
  push_cast
  ring

/-- Uniform H^2 bound for smooth periodic initial data g. -/
private lemma initial_h2_bound (g : ℝ → ℂ) (hp : Function.Periodic g period)
    (hc : ContDiff ℝ ∞ g) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ S : Finset ℤ,
      ∑ k ∈ S, (weight 2 k * ‖pairing g (testFn k)‖) ^ 2 ≤ Cg := by
  have hc1 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hc).2
  have hc2 : ContDiff ℝ ∞ (deriv (deriv g)) := (contDiff_infty_iff_deriv.mp hc1).2
  have hc3 : ContDiff ℝ ∞ (deriv (deriv (deriv g))) := (contDiff_infty_iff_deriv.mp hc2).2
  have hp1 : Function.Periodic (deriv g) period := periodic_deriv hp
  have hp2 : Function.Periodic (deriv (deriv g)) period := periodic_deriv hp1
  obtain ⟨M3, hM3_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc3.continuous.continuousOn (s := Icc 0 period))
  let B : ℝ := max M3 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB_bound : ∀ x ∈ Icc (0 : ℝ) period, ‖deriv (deriv (deriv g)) x‖ ≤ B := fun x hx =>
    (hM3_bound x hx).trans (le_max_left _ _)
  have hterm : ∀ k : ℤ, k ≠ 0 →
      (weight 2 k * ‖pairing g (testFn k)‖) ^ 2 ≤ 4 * B ^ 2 * ((1 : ℝ) / (k : ℝ) ^ 2) := by
    intro k hk
    have h1 := norm_pairing_eq_div_norm_pairing_deriv hp hc k hk
    have h2 := norm_pairing_eq_div_norm_pairing_deriv hp1 hc1 k hk
    have h3 := norm_pairing_eq_div_norm_pairing_deriv hp2 hc2 k hk
    have hnorm3 : ‖pairing (deriv (deriv (deriv g))) (testFn k)‖ ≤ B :=
      norm_pairing_le_of_bound hB_bound k
    have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
    have hk_ge1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      exact_mod_cast this
    have hk_sq_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      nlinarith [sq_abs (k : ℝ)]
    have hgk : ‖pairing g (testFn k)‖ ≤ B / |(k : ℝ)| ^ 3 := by
      rw [h1, h2, h3]
      calc ‖pairing (deriv (deriv (deriv g))) (testFn k)‖ / |(k : ℝ)| / |(k : ℝ)| / |(k : ℝ)|
          = ‖pairing (deriv (deriv (deriv g))) (testFn k)‖ / |(k : ℝ)| ^ 3 := by ring
        _ ≤ B / |(k : ℝ)| ^ 3 := div_le_div_of_nonneg_right hnorm3 (by positivity)
    have hw : weight 2 k ≤ 2 * (k : ℝ) ^ 2 := by
      rw [weight_two]; linarith
    have hprod : weight 2 k * ‖pairing g (testFn k)‖ ≤ 2 * B / |(k : ℝ)| := by
      calc weight 2 k * ‖pairing g (testFn k)‖
          ≤ (2 * (k : ℝ) ^ 2) * (B / |(k : ℝ)| ^ 3) :=
            mul_le_mul hw hgk (norm_nonneg _) (by positivity)
        _ = 2 * B / |(k : ℝ)| := by
            have habs_sq : (k : ℝ) ^ 2 = |(k : ℝ)| ^ 2 := (sq_abs _).symm
            rw [habs_sq]
            field_simp [hk_pos.ne']
    have hnn1 : 0 ≤ weight 2 k * ‖pairing g (testFn k)‖ :=
      mul_nonneg (weight_pos 2 k).le (norm_nonneg _)
    have hnn2 : 0 ≤ 2 * B / |(k : ℝ)| := by positivity
    have hsq : (weight 2 k * ‖pairing g (testFn k)‖) ^ 2 ≤ (2 * B / |(k : ℝ)|) ^ 2 := by
      nlinarith
    calc (weight 2 k * ‖pairing g (testFn k)‖) ^ 2
        ≤ (2 * B / |(k : ℝ)|) ^ 2 := hsq
      _ = 4 * B ^ 2 * ((1 : ℝ) / (k : ℝ) ^ 2) := by
          rw [div_pow, sq_abs]; ring
  let Cg : ℝ := (weight 2 0 * ‖pairing g (testFn 0)‖) ^ 2 +
    4 * B ^ 2 * ∑' k : ℤ, (1 : ℝ) / (k : ℝ) ^ 2
  refine ⟨Cg, by positivity, fun S => ?_⟩
  have hsum_le : ∑ k ∈ S, (weight 2 k * ‖pairing g (testFn k)‖) ^ 2 ≤
      (weight 2 0 * ‖pairing g (testFn 0)‖) ^ 2 +
        ∑ k ∈ S.erase 0, (4 * B ^ 2 * ((1 : ℝ) / (k : ℝ) ^ 2)) := by
    by_cases h0 : (0 : ℤ) ∈ S
    · rw [← Finset.add_sum_erase S _ h0]
      gcongr with k hk
      exact hterm k (Finset.ne_of_mem_erase hk)
    · rw [Finset.erase_eq_of_notMem h0]
      have hsub : ∑ k ∈ S, (weight 2 k * ‖pairing g (testFn k)‖) ^ 2 ≤
          ∑ k ∈ S, (4 * B ^ 2 * ((1 : ℝ) / (k : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun k hk => hterm k (fun h => h0 (h ▸ hk))
      linarith [sq_nonneg (weight 2 0 * ‖pairing g (testFn 0)‖)]
  have htail : ∑ k ∈ S.erase 0, (4 * B ^ 2 * ((1 : ℝ) / (k : ℝ) ^ 2)) ≤
      4 * B ^ 2 * ∑' k : ℤ, (1 : ℝ) / (k : ℝ) ^ 2 := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact summable_one_div_int_sq.sum_le_tsum (S.erase 0) (fun k _ => by positivity)
  linarith

/-- Fundamental theorem of calculus for ∫_s^t a * exp(a * τ) dτ = exp(a * t) - exp(a * s). -/
private lemma integral_mul_exp_complex (a : ℝ) (s t : ℝ) :
    ∫ τ in s..t, (a : ℂ) * Complex.exp ((a : ℂ) * (τ : ℂ)) =
      Complex.exp ((a : ℂ) * (t : ℂ)) - Complex.exp ((a : ℂ) * (s : ℂ)) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ : ℝ => Complex.exp ((a : ℂ) * (τ : ℂ))) (fun τ _ => ?_) ?_
  · have h1 : HasDerivAt (fun x : ℝ => (a : ℂ) * (x : ℂ)) (a : ℂ) τ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (a : ℂ)
    simpa [mul_comm] using h1.cexp
  · exact (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable s t

/-- Continuity of the primitive x ↦ ∫_0^x f on [0, t] from IntervalIntegrable f volume 0 t. -/
private lemma continuousOn_primitive_Icc {f : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) :
    ContinuousOn (fun x => ∫ τ in (0 : ℝ)..x, f τ) (Icc 0 t) := by
  have hint : IntegrableOn f (uIcc 0 t) volume := by
    rw [uIcc_of_le ht]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hf
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  rwa [uIcc_of_le ht] at hprim

/-- Duhamel formula for a linear scalar Volterra equation on [0, T], proved directly via Fubini. -/
private lemma duhamel_formula {T a : ℝ} (hT : 0 ≤ T) (c0 : ℂ)
    {y0 rhs h : ℝ → ℂ}
    (hrhs : IntervalIntegrable rhs volume 0 T)
    (hh : IntervalIntegrable h volume 0 T)
    (hrhs_eq : ∀ᵐ τ ∂timeMeasure T, rhs τ = -(a : ℂ) * y0 τ + h τ)
    (hy0_eq : ∀ᵐ t ∂timeMeasure T, y0 t = c0 + ∫ τ in (0 : ℝ)..t, rhs τ) :
    ∀ t ∈ Icc (0 : ℝ) T,
      c0 + ∫ τ in (0 : ℝ)..t, rhs τ =
        Complex.exp (-(a : ℂ) * (t : ℂ)) *
          (c0 + ∫ τ in (0 : ℝ)..t, Complex.exp ((a : ℂ) * (τ : ℂ)) * h τ) := by
  intro t ht
  set y : ℝ → ℂ := fun s => c0 + ∫ τ in (0 : ℝ)..s, rhs τ
  have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hrhs_t : IntervalIntegrable rhs volume 0 t :=
    hrhs.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht))
  have hh_t : IntervalIntegrable h volume 0 t :=
    hh.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht))
  have hcont_exp : Continuous (fun τ : ℝ => Complex.exp ((a : ℂ) * (τ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hcont_prim : ContinuousOn (fun x => ∫ τ in (0 : ℝ)..x, rhs τ) (Icc 0 t) :=
    continuousOn_primitive_Icc ht.1 hrhs_t
  have hcont_y : ContinuousOn y (Icc 0 t) := continuousOn_const.add hcont_prim
  have hy_int : IntervalIntegrable y volume 0 t :=
    hcont_y.intervalIntegrable_of_Icc ht.1
  have hμ_le : volume.restrict (Ioc (0 : ℝ) t) ≤ timeMeasure T :=
    Measure.restrict_mono hsub le_rfl
  have hh_ae : ∀ᵐ (τ : ℝ) ∂volume.restrict (Ioc (0 : ℝ) t),
      Complex.exp ((a : ℂ) * (τ : ℂ)) * h τ =
        Complex.exp ((a : ℂ) * (τ : ℂ)) * rhs τ +
          (a : ℂ) * Complex.exp ((a : ℂ) * (τ : ℂ)) * y τ := by
    filter_upwards [ae_mono hμ_le hrhs_eq, ae_mono hμ_le hy0_eq] with τ h1 h2
    rw [h1, h2]
    dsimp only [y]
    ring
  have hsplit : ∫ τ in (0 : ℝ)..t, Complex.exp ((a : ℂ) * (τ : ℂ)) * h τ =
      (∫ τ in (0 : ℝ)..t, Complex.exp ((a : ℂ) * (τ : ℂ)) * rhs τ) +
        (∫ τ in (0 : ℝ)..t, (a : ℂ) * Complex.exp ((a : ℂ) * (τ : ℂ)) * y τ) := by
    rw [intervalIntegral.integral_of_le ht.1, integral_congr_ae hh_ae,
      ← intervalIntegral.integral_of_le ht.1]
    have hint1 : IntervalIntegrable (fun τ => Complex.exp ((a : ℂ) * (τ : ℂ)) * rhs τ) volume 0 t :=
      hrhs_t.continuousOn_mul hcont_exp.continuousOn
    have hint2 : IntervalIntegrable
        (fun τ => (a : ℂ) * Complex.exp ((a : ℂ) * (τ : ℂ)) * y τ) volume 0 t :=
      hy_int.continuousOn_mul (continuous_const.mul hcont_exp).continuousOn
    exact intervalIntegral.integral_add hint1 hint2
  have hfubini : ∫ τ in (0 : ℝ)..t, (a : ℂ) * Complex.exp ((a : ℂ) * (τ : ℂ)) *
        (∫ s in (0 : ℝ)..τ, rhs s) =
      Complex.exp ((a : ℂ) * (t : ℂ)) * (∫ s in (0 : ℝ)..t, rhs s) -
        ∫ s in (0 : ℝ)..t, Complex.exp ((a : ℂ) * (s : ℂ)) * rhs s := by
    set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) t)
    set Tset : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
    set F : ℝ → ℝ → ℂ := fun τ s =>
      Tset.indicator (fun p => (a : ℂ) * Complex.exp ((a : ℂ) * (p.1 : ℂ)) * rhs p.2) (τ, s)
    have hTset_meas : MeasurableSet Tset :=
      (isClosed_le continuous_snd continuous_fst).measurableSet
    have hrhs_int_μ : Integrable rhs μ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hrhs_t
    have hrhs_meas : AEStronglyMeasurable rhs μ := hrhs_int_μ.aestronglyMeasurable
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
      have hunc : Function.uncurry F =
          Tset.indicator (fun p : ℝ × ℝ => (a : ℂ) * Complex.exp ((a : ℂ) * (p.1 : ℂ)) * rhs p.2) := by
        ext ⟨τ, s⟩; rfl
      rw [hunc]
      refine AEStronglyMeasurable.indicator ?_ hTset_meas
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => (a : ℂ) * Complex.exp ((a : ℂ) * (p.1 : ℂ)))
          (μ.prod μ) :=
        ((continuous_const.mul hcont_exp).comp continuous_fst).aestronglyMeasurable
      exact h1.mul hrhs_meas.comp_snd
    have hC_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioc (0 : ℝ) t,
        ‖(a : ℂ) * Complex.exp ((a : ℂ) * (τ : ℂ))‖ ≤ C := by
      obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuous_const.mul hcont_exp).continuousOn (s := Icc 0 t))
      exact ⟨max C0 0, le_max_right _ _, fun τ hτ =>
        (hC0 τ ⟨hτ.1.le, hτ.2⟩).trans (le_max_left _ _)⟩
    obtain ⟨C, hC0, hC⟩ := hC_bound
    have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hdom_int : Integrable (fun p : ℝ × ℝ => C * ‖rhs p.2‖) (μ.prod μ) :=
      (integrable_const C).mul_prod hrhs_int_μ.norm
    have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
      refine hdom_int.mono' hF_meas ?_
      have hae1 : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Ioc (0 : ℝ) t :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae1] with p hp1
      change ‖Tset.indicator (fun q : ℝ × ℝ =>
        (a : ℂ) * Complex.exp ((a : ℂ) * (q.1 : ℂ)) * rhs q.2) p‖ ≤ C * ‖rhs p.2‖
      by_cases hp : p ∈ Tset
      · rw [Set.indicator_of_mem hp, norm_mul]
        exact mul_le_mul_of_nonneg_right (hC p.1 hp1) (norm_nonneg _)
      · rw [Set.indicator_of_notMem hp, norm_zero]
        exact mul_nonneg hC0 (norm_nonneg _)
    have hswap := MeasureTheory.integral_integral_swap hF_int
    have hlhs : ∫ τ in (0 : ℝ)..t, (a : ℂ) * Complex.exp ((a : ℂ) * (τ : ℂ)) *
          (∫ s in (0 : ℝ)..τ, rhs s) = ∫ τ, ∫ s, F τ s ∂μ ∂μ := by
      rw [intervalIntegral.integral_of_le ht.1]
      refine setIntegral_congr_fun measurableSet_Ioc (fun τ hτ => ?_)
      rw [intervalIntegral.integral_of_le hτ.1.le, ← integral_const_mul]
      have hset : Ioc (0 : ℝ) τ = Ioc (0 : ℝ) t ∩ Iic τ := by
        ext s; simp only [mem_Ioc, mem_inter_iff, mem_Iic]; constructor <;> intro hs
        · exact ⟨⟨hs.1, hs.2.trans hτ.2⟩, hs.2⟩
        · exact ⟨hs.1.1, hs.2⟩
      rw [hset, Set.inter_comm, ← Measure.restrict_restrict measurableSet_Iic,
        ← integral_indicator measurableSet_Iic]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : s ≤ τ
      · simp [F, Tset, hs]
      · simp [F, Tset, hs]
    have hrhs_swap : ∫ s, ∫ τ, F τ s ∂μ ∂μ =
        Complex.exp ((a : ℂ) * (t : ℂ)) * (∫ s in (0 : ℝ)..t, rhs s) -
          ∫ s in (0 : ℝ)..t, Complex.exp ((a : ℂ) * (s : ℂ)) * rhs s := by
      have hinner : ∀ s ∈ Ioc (0 : ℝ) t,
          ∫ τ, F τ s ∂μ =
            (Complex.exp ((a : ℂ) * (t : ℂ)) - Complex.exp ((a : ℂ) * (s : ℂ))) * rhs s := by
        intro s hs
        have hI : ∫ τ, F τ s ∂μ =
            ∫ τ in Ici s, (a : ℂ) * Complex.exp ((a : ℂ) * (τ : ℂ)) * rhs s ∂μ := by
          rw [← integral_indicator measurableSet_Ici]
          refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
          by_cases hle : s ≤ τ
          · simp [F, Tset, hle]
          · simp [F, Tset, hle]
        rw [hI, Measure.restrict_restrict measurableSet_Ici]
        have hset : Ici s ∩ Ioc (0 : ℝ) t = Icc s t := by
          ext τ; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]; constructor <;> intro hτ
          · exact ⟨hτ.1, hτ.2.2⟩
          · exact ⟨hτ.1, lt_of_lt_of_le hs.1 hτ.1, hτ.2⟩
        rw [hset, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_mul_const,
          integral_mul_exp_complex]
      rw [setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le ht.1]
      have hfun : (fun s : ℝ => (Complex.exp ((a : ℂ) * (t : ℂ)) -
            Complex.exp ((a : ℂ) * (s : ℂ))) * rhs s) =
          fun s : ℝ => Complex.exp ((a : ℂ) * (t : ℂ)) * rhs s -
            Complex.exp ((a : ℂ) * (s : ℂ)) * rhs s := by
        ext s; ring
      rw [hfun, intervalIntegral.integral_sub (hrhs_t.const_mul _)
        (hrhs_t.continuousOn_mul hcont_exp.continuousOn), intervalIntegral.integral_const_mul]
    rw [hlhs, hswap, hrhs_swap]
  have hsecond : ∫ τ in (0 : ℝ)..t, (a : ℂ) * Complex.exp ((a : ℂ) * (τ : ℂ)) * y τ =
      c0 * (Complex.exp ((a : ℂ) * (t : ℂ)) - 1) +
        (Complex.exp ((a : ℂ) * (t : ℂ)) * (∫ s in (0 : ℝ)..t, rhs s) -
          ∫ s in (0 : ℝ)..t, Complex.exp ((a : ℂ) * (s : ℂ)) * rhs s) := by
    have hfun : (fun τ : ℝ => (a : ℂ) * Complex.exp ((a : ℂ) * (τ : ℂ)) * y τ) =
        fun τ : ℝ => (a : ℂ) * Complex.exp ((a : ℂ) * (τ : ℂ)) * c0 +
          (a : ℂ) * Complex.exp ((a : ℂ) * (τ : ℂ)) * (∫ s in (0 : ℝ)..τ, rhs s) := by
      ext τ; dsimp only [y]; ring
    rw [hfun]
    have hint_a : IntervalIntegrable
        (fun τ : ℝ => (a : ℂ) * Complex.exp ((a : ℂ) * (τ : ℂ)) * c0) volume 0 t :=
      ((continuous_const.mul hcont_exp).mul continuous_const).intervalIntegrable 0 t
    have hint_b : IntervalIntegrable
        (fun τ : ℝ => (a : ℂ) * Complex.exp ((a : ℂ) * (τ : ℂ)) * (∫ s in (0 : ℝ)..τ, rhs s))
        volume 0 t :=
      (((continuous_const.mul hcont_exp).continuousOn).mul hcont_prim).intervalIntegrable_of_Icc ht.1
    rw [intervalIntegral.integral_add hint_a hint_b, intervalIntegral.integral_mul_const,
      integral_mul_exp_complex, hfubini]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  have hmain : Complex.exp ((a : ℂ) * (t : ℂ)) * y t =
      c0 + ∫ τ in (0 : ℝ)..t, Complex.exp ((a : ℂ) * (τ : ℂ)) * h τ := by
    rw [hsplit, hsecond]
    dsimp only [y]
    ring
  calc y t = Complex.exp (-(a : ℂ) * (t : ℂ)) * (Complex.exp ((a : ℂ) * (t : ℂ)) * y t) := by
        rw [← mul_assoc, ← Complex.exp_add]
        have : -(a : ℂ) * (t : ℂ) + (a : ℂ) * (t : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero, one_mul]
    _ = Complex.exp (-(a : ℂ) * (t : ℂ)) *
          (c0 + ∫ τ in (0 : ℝ)..t, Complex.exp ((a : ℂ) * (τ : ℂ)) * h τ) := by
        rw [hmain]

/-- Elementary inequality: for α ∈ [0, 1] and x ≥ 0, x^α * exp(-x) ≤ 1. -/
private lemma rpow_mul_exp_neg_le_one {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hx : 0 ≤ x) :
    x ^ α * Real.exp (-x) ≤ 1 := by
  by_cases hx1 : x ≤ 1
  · have h1 : x ^ α ≤ 1 := by
      rcases eq_or_lt_of_le hα0 with rfl | hα_pos
      · simp
      · calc x ^ α ≤ 1 ^ α := Real.rpow_le_rpow hx hx1 hα0
          _ = 1 := Real.one_rpow α
    have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-x), Real.rpow_nonneg hx α]
  · have hxgt : 1 < x := lt_of_not_ge hx1
    have h1 : x ^ α ≤ x := by
      calc x ^ α ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxgt.le hα1
        _ = x := Real.rpow_one x
    have h2 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h3 : x ^ α ≤ Real.exp x := h1.trans h2
    calc x ^ α * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Elementary integral Cauchy-Schwarz via quadratic nonnegativity. -/
private lemma integral_cauchy_schwarz {t : ℝ} (ht : 0 ≤ t) {a b : ℝ → ℝ}
    (ha2 : IntervalIntegrable (fun τ => a τ ^ 2) volume 0 t)
    (hab : IntervalIntegrable (fun τ => a τ * b τ) volume 0 t)
    (hb2 : IntervalIntegrable (fun τ => b τ ^ 2) volume 0 t)
    (hA_pos : 0 < ∫ τ in (0 : ℝ)..t, a τ ^ 2) :
    (∫ τ in (0 : ℝ)..t, a τ * b τ) ^ 2 ≤
      (∫ τ in (0 : ℝ)..t, a τ ^ 2) * (∫ τ in (0 : ℝ)..t, b τ ^ 2) := by
  set A := ∫ τ in (0 : ℝ)..t, a τ ^ 2
  set B := ∫ τ in (0 : ℝ)..t, a τ * b τ
  set D := ∫ τ in (0 : ℝ)..t, b τ ^ 2
  set lam := B / A
  have hnonneg : 0 ≤ ∫ τ in (0 : ℝ)..t, (lam * a τ - b τ) ^ 2 :=
    intervalIntegral.integral_nonneg ht (fun τ _ => sq_nonneg _)
  have hexp : (fun τ => (lam * a τ - b τ) ^ 2) =
      fun τ => (lam ^ 2 * a τ ^ 2 - 2 * lam * (a τ * b τ)) + b τ ^ 2 := by
    ext τ; ring
  rw [hexp, intervalIntegral.integral_add ((ha2.const_mul _).sub (hab.const_mul _)) hb2,
    intervalIntegral.integral_sub (ha2.const_mul _) (hab.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnonneg
  have hsimp : lam ^ 2 * A - 2 * lam * B + D = D - B ^ 2 / A := by
    dsimp only [lam]
    field_simp [hA_pos.ne']
    ring
  rw [hsimp] at hnonneg
  have hdiv : B ^ 2 / A ≤ D := by linarith
  have hmul : B ^ 2 ≤ D * A := (div_le_iff₀ hA_pos).mp hdiv
  linarith

/-- Pointwise Duhamel mode bound for a single nonzero frequency k ≠ 0. -/
private lemma duhamel_nonzero_mode_bound {T s s' M t : ℝ} {Vf : ℝ → CoeffSpace}
    {fk : ℤ → ℝ → ℂ} {k : ℤ}
    (hT : 0 ≤ T) (hs'_pos : 0 < s') (hs'_le1 : s' ≤ 1) (hs'_le_s : s' ≤ s)
    (hM0 : 0 ≤ M) (ht_pos : 0 < t) (ht_le : t ≤ T) (hk0 : k ≠ 0)
    (hVf_bound : ∀ᵐ τ ∂timeMeasure T, ‖Vf τ‖ ≤ M)
    (hfk_def : ∀ τ, fk k τ = ((weight s k)⁻¹ : ℝ) • Vf τ k)
    (hfk_meas : AEStronglyMeasurable (fk k) (timeMeasure T))
    (hfk_bound : ∀ᵐ τ ∂timeMeasure T, ‖fk k τ‖ ≤ M)
    (hfk_int : IntervalIntegrable (fk k) volume 0 T) :
    (weight 2 k * ‖∫ τ in (0 : ℝ)..t,
        Complex.exp ((-(k : ℝ) ^ 2 * (t - τ) : ℝ) : ℂ) * fk k τ‖) ^ 2 ≤
      ∫ τ in (0 : ℝ)..t, 4 * (t - τ) ^ (s' - 1) * (weight s k * ‖fk k τ‖) ^ 2 := by
  have ht : t ∈ Icc (0 : ℝ) T := ⟨ht_pos.le, ht_le⟩
  have hμ_le : volume.restrict (Ioc (0 : ℝ) t) ≤ timeMeasure T :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht_le)) le_rfl
  have hk_sq_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast this
    nlinarith [sq_abs (k : ℝ)]
  have hk_sq_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by linarith
  have hfk_t : IntervalIntegrable (fk k) volume 0 t :=
    hfk_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht))
  have hsing_int : IntervalIntegrable (fun τ : ℝ => (t - τ) ^ (s' - 1)) volume 0 t := by
    have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
      (by linarith : -1 < s' - 1)).comp_sub_left t
    simpa [sub_zero, sub_self] using h1.symm
  -- Step 1: norm of integral ≤ ∫ exp(-k^2 (t - τ)) * ‖fk k τ‖
  have hnorm_I : ‖∫ τ in (0 : ℝ)..t,
        Complex.exp ((-(k : ℝ) ^ 2 * (t - τ) : ℝ) : ℂ) * fk k τ‖ ≤
      ∫ τ in (0 : ℝ)..t, Real.exp (-(k : ℝ) ^ 2 * (t - τ)) * ‖fk k τ‖ := by
    calc ‖∫ τ in (0 : ℝ)..t, Complex.exp ((-(k : ℝ) ^ 2 * (t - τ) : ℝ) : ℂ) * fk k τ‖
        ≤ ∫ τ in (0 : ℝ)..t,
            ‖Complex.exp ((-(k : ℝ) ^ 2 * (t - τ) : ℝ) : ℂ) * fk k τ‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht_pos.le
      _ = ∫ τ in (0 : ℝ)..t, Real.exp (-(k : ℝ) ^ 2 * (t - τ)) * ‖fk k τ‖ := by
          congr 1; ext τ
          rw [norm_mul, Complex.norm_exp_ofReal]
  -- Step 2: Cauchy-Schwarz
  let aFn : ℝ → ℝ := fun τ => Real.exp (-(k : ℝ) ^ 2 * (t - τ) / 2)
  let bFn : ℝ → ℝ := fun τ => Real.exp (-(k : ℝ) ^ 2 * (t - τ) / 2) * ‖fk k τ‖
  have hexp_cont : Continuous (fun τ : ℝ => Real.exp (-(k : ℝ) ^ 2 * (t - τ))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have ha2_eq : (fun τ => aFn τ ^ 2) = fun τ => Real.exp (-(k : ℝ) ^ 2 * (t - τ)) := by
    ext τ; dsimp only [aFn]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hab_eq : (fun τ => aFn τ * bFn τ) =
      fun τ => Real.exp (-(k : ℝ) ^ 2 * (t - τ)) * ‖fk k τ‖ := by
    ext τ; dsimp only [aFn, bFn]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hb2_eq : (fun τ => bFn τ ^ 2) =
      fun τ => Real.exp (-(k : ℝ) ^ 2 * (t - τ)) * ‖fk k τ‖ ^ 2 := by
    ext τ; dsimp only [bFn]; rw [mul_pow, sq, ← Real.exp_add]; congr 2; ring
  have ha2_int : IntervalIntegrable (fun τ => aFn τ ^ 2) volume 0 t := by
    rw [ha2_eq]; exact hexp_cont.intervalIntegrable 0 t
  have hab_int : IntervalIntegrable (fun τ => aFn τ * bFn τ) volume 0 t := by
    rw [hab_eq]; exact hfk_t.norm.continuousOn_mul hexp_cont.continuousOn
  have hfk_sq_int : IntervalIntegrable (fun τ => ‖fk k τ‖ ^ 2) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) := ⟨by simp⟩
    refine (integrable_const (M ^ 2)).mono'
      ((hfk_meas.mono_measure hμ_le).norm.pow 2) ?_
    filter_upwards [ae_mono hμ_le hfk_bound] with τ hτ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (fk k τ)]
  have hexp_f2_int : IntervalIntegrable
      (fun τ => Real.exp (-(k : ℝ) ^ 2 * (t - τ)) * ‖fk k τ‖ ^ 2) volume 0 t :=
    hfk_sq_int.continuousOn_mul hexp_cont.continuousOn
  have hb2_int : IntervalIntegrable (fun τ => bFn τ ^ 2) volume 0 t := by
    rwa [hb2_eq]
  have hA_val : ∫ τ in (0 : ℝ)..t, aFn τ ^ 2 = (1 - Real.exp (-(k : ℝ) ^ 2 * t)) / (k : ℝ) ^ 2 := by
    rw [ha2_eq]
    have hftc : ∫ τ in (0 : ℝ)..t, Real.exp (-(k : ℝ) ^ 2 * (t - τ)) =
        Real.exp (-(k : ℝ) ^ 2 * (t - t)) / (k : ℝ) ^ 2 -
          Real.exp (-(k : ℝ) ^ 2 * (t - 0)) / (k : ℝ) ^ 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ => Real.exp (-(k : ℝ) ^ 2 * (t - x)) / (k : ℝ) ^ 2) (fun τ _ => ?_) ?_
      · have hd1 : HasDerivAt (fun x : ℝ => -(k : ℝ) ^ 2 * (t - x)) ((k : ℝ) ^ 2) τ := by
          have := (hasDerivAt_const τ t).sub (hasDerivAt_id τ)
          simpa using this.const_mul (-(k : ℝ) ^ 2)
        have hd2 := hd1.exp
        have hd3 := hd2.div_const ((k : ℝ) ^ 2)
        have hsimp : Real.exp (-(k : ℝ) ^ 2 * (t - τ)) * (k : ℝ) ^ 2 / (k : ℝ) ^ 2 =
            Real.exp (-(k : ℝ) ^ 2 * (t - τ)) := mul_div_cancel_right₀ _ hk_sq_pos.ne'
        rwa [hsimp] at hd3
      · exact hexp_cont.intervalIntegrable 0 t
    rw [hftc, sub_self, mul_zero, Real.exp_zero, sub_zero, sub_div]
  have hA_pos : 0 < ∫ τ in (0 : ℝ)..t, aFn τ ^ 2 := by
    rw [hA_val]
    have hexp_lt : Real.exp (-(k : ℝ) ^ 2 * t) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    exact div_pos (by linarith) hk_sq_pos
  have hA_le : ∫ τ in (0 : ℝ)..t, aFn τ ^ 2 ≤ 1 / (k : ℝ) ^ 2 := by
    rw [hA_val]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(k : ℝ) ^ 2 * t)]) hk_sq_pos.le
  have hcs := integral_cauchy_schwarz ht_pos.le ha2_int hab_int hb2_int hA_pos
  rw [hab_eq, hb2_eq] at hcs
  have hI_sq : ‖∫ τ in (0 : ℝ)..t,
        Complex.exp ((-(k : ℝ) ^ 2 * (t - τ) : ℝ) : ℂ) * fk k τ‖ ^ 2 ≤
      (1 / (k : ℝ) ^ 2) * ∫ τ in (0 : ℝ)..t, Real.exp (-(k : ℝ) ^ 2 * (t - τ)) * ‖fk k τ‖ ^ 2 := by
    have h1 : ‖∫ τ in (0 : ℝ)..t,
          Complex.exp ((-(k : ℝ) ^ 2 * (t - τ) : ℝ) : ℂ) * fk k τ‖ ^ 2 ≤
        (∫ τ in (0 : ℝ)..t, Real.exp (-(k : ℝ) ^ 2 * (t - τ)) * ‖fk k τ‖) ^ 2 := by
      nlinarith [norm_nonneg (∫ τ in (0 : ℝ)..t,
        Complex.exp ((-(k : ℝ) ^ 2 * (t - τ) : ℝ) : ℂ) * fk k τ)]
    have hD_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, Real.exp (-(k : ℝ) ^ 2 * (t - τ)) * ‖fk k τ‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht_pos.le (fun τ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    calc ‖∫ τ in (0 : ℝ)..t, Complex.exp ((-(k : ℝ) ^ 2 * (t - τ) : ℝ) : ℂ) * fk k τ‖ ^ 2
        ≤ (∫ τ in (0 : ℝ)..t, aFn τ ^ 2) *
            (∫ τ in (0 : ℝ)..t, Real.exp (-(k : ℝ) ^ 2 * (t - τ)) * ‖fk k τ‖ ^ 2) :=
          h1.trans hcs
      _ ≤ (1 / (k : ℝ) ^ 2) *
            (∫ τ in (0 : ℝ)..t, Real.exp (-(k : ℝ) ^ 2 * (t - τ)) * ‖fk k τ‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hA_le hD_nn
  -- Step 3: pointwise bound
  have hpt : ∀ τ ∈ Ioo (0 : ℝ) t,
      ((weight 2 k) ^ 2 / (k : ℝ) ^ 2) * (Real.exp (-(k : ℝ) ^ 2 * (t - τ)) * ‖fk k τ‖ ^ 2) ≤
        4 * (t - τ) ^ (s' - 1) * (weight s k * ‖fk k τ‖) ^ 2 := by
    intro τ hτ
    have hu : 0 < t - τ := sub_pos.mpr hτ.2
    have hbase1 : (1 : ℝ) ≤ 1 + (k : ℝ) ^ 2 := by linarith
    have hrat : (weight 2 k) ^ 2 / (k : ℝ) ^ 2 ≤ 2 * (1 + (k : ℝ) ^ 2) := by
      rw [weight_two, div_le_iff₀ hk_sq_pos]
      nlinarith
    have hpow1 : (1 + (k : ℝ) ^ 2) = (1 + (k : ℝ) ^ 2) ^ (1 - s') * (1 + (k : ℝ) ^ 2) ^ s' := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + (k : ℝ) ^ 2)]
      have : 1 - s' + s' = 1 := by ring
      rw [this, Real.rpow_one]
    have hpow2 : (1 + (k : ℝ) ^ 2) ^ s' ≤ (1 + (k : ℝ) ^ 2) ^ s :=
      Real.rpow_le_rpow_of_exponent_le hbase1 hs'_le_s
    have hpow3 : (1 + (k : ℝ) ^ 2) ^ (1 - s') ≤ 2 * ((k : ℝ) ^ 2) ^ (1 - s') := by
      have hle2 : 1 + (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by linarith
      calc (1 + (k : ℝ) ^ 2) ^ (1 - s')
          ≤ (2 * (k : ℝ) ^ 2) ^ (1 - s') :=
            Real.rpow_le_rpow (by positivity) hle2 (by linarith)
        _ = 2 ^ (1 - s') * ((k : ℝ) ^ 2) ^ (1 - s') :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ 2 * ((k : ℝ) ^ 2) ^ (1 - s') := by
            have h2le : (2 : ℝ) ^ (1 - s') ≤ 2 := by
              calc (2 : ℝ) ^ (1 - s') ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                _ = 2 := Real.rpow_one 2
            exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (by positivity) _)
    have hexp_pt : ((k : ℝ) ^ 2) ^ (1 - s') * Real.exp (-(k : ℝ) ^ 2 * (t - τ)) ≤
        (t - τ) ^ (s' - 1) := by
      have hx_nn : 0 ≤ (k : ℝ) ^ 2 * (t - τ) := mul_nonneg hk_sq_pos.le hu.le
      have hkey := rpow_mul_exp_neg_le_one (α := 1 - s') (x := (k : ℝ) ^ 2 * (t - τ))
        (by linarith) (by linarith) hx_nn
      rw [Real.mul_rpow hk_sq_pos.le hu.le] at hkey
      have hinv : (t - τ) ^ (s' - 1) = 1 / (t - τ) ^ (1 - s') := by
        rw [one_div, ← Real.rpow_neg hu.le]
        congr 1; ring
      rw [hinv, le_div_iff₀ (Real.rpow_pos_of_pos hu _)]
      have hneg : -((k : ℝ) ^ 2 * (t - τ)) = -(k : ℝ) ^ 2 * (t - τ) := by ring
      rw [hneg] at hkey
      linarith
    have hcoef_le : ((weight 2 k) ^ 2 / (k : ℝ) ^ 2) * Real.exp (-(k : ℝ) ^ 2 * (t - τ)) ≤
        4 * (t - τ) ^ (s' - 1) * (weight s k) ^ 2 := by
      rw [weight_sq s k]
      calc ((weight 2 k) ^ 2 / (k : ℝ) ^ 2) * Real.exp (-(k : ℝ) ^ 2 * (t - τ))
          ≤ (2 * (1 + (k : ℝ) ^ 2)) * Real.exp (-(k : ℝ) ^ 2 * (t - τ)) :=
            mul_le_mul_of_nonneg_right hrat (Real.exp_pos _).le
        _ = 2 * ((1 + (k : ℝ) ^ 2) ^ (1 - s') * (1 + (k : ℝ) ^ 2) ^ s') *
              Real.exp (-(k : ℝ) ^ 2 * (t - τ)) := by rw [← hpow1]
        _ ≤ 2 * ((2 * ((k : ℝ) ^ 2) ^ (1 - s')) * (1 + (k : ℝ) ^ 2) ^ s) *
              Real.exp (-(k : ℝ) ^ 2 * (t - τ)) := by gcongr
        _ = 4 * (((k : ℝ) ^ 2) ^ (1 - s') * Real.exp (-(k : ℝ) ^ 2 * (t - τ))) *
              (1 + (k : ℝ) ^ 2) ^ s := by ring
        _ ≤ 4 * (t - τ) ^ (s' - 1) * (1 + (k : ℝ) ^ 2) ^ s := by gcongr
    calc ((weight 2 k) ^ 2 / (k : ℝ) ^ 2) *
          (Real.exp (-(k : ℝ) ^ 2 * (t - τ)) * ‖fk k τ‖ ^ 2)
        = (((weight 2 k) ^ 2 / (k : ℝ) ^ 2) * Real.exp (-(k : ℝ) ^ 2 * (t - τ))) *
            ‖fk k τ‖ ^ 2 := by ring
      _ ≤ (4 * (t - τ) ^ (s' - 1) * (weight s k) ^ 2) * ‖fk k τ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)
      _ = 4 * (t - τ) ^ (s' - 1) * (weight s k * ‖fk k τ‖) ^ 2 := by ring
  -- Integrability of RHS and LHS
  have hrhs_k_int : IntervalIntegrable
      (fun τ => 4 * (t - τ) ^ (s' - 1) * (weight s k * ‖fk k τ‖) ^ 2) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le]
    have hdom : IntegrableOn (fun τ => 4 * M ^ 2 * (t - τ) ^ (s' - 1)) (Ioc 0 t) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp hsing_int).const_mul (4 * M ^ 2)
    have hmeas : AEStronglyMeasurable
        (fun τ => 4 * (t - τ) ^ (s' - 1) * (weight s k * ‖fk k τ‖) ^ 2)
        (volume.restrict (Ioc 0 t)) :=
      ((((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp hsing_int).aestronglyMeasurable).const_mul 4).mul
        (((hfk_meas.mono_measure hμ_le).norm.const_mul (weight s k)).pow 2)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_mono hμ_le hVf_bound, ae_restrict_mem measurableSet_Ioc] with τ hτ_M hτ_mem
    have hwk_le : weight s k * ‖fk k τ‖ ≤ M := by
      rw [hfk_def τ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos s k).le),
        ← mul_assoc, mul_inv_cancel₀ (weight_pos s k).ne', one_mul]
      exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (Vf τ) k).trans hτ_M
    have hnonneg_rpow : 0 ≤ (t - τ) ^ (s' - 1) :=
      Real.rpow_nonneg (sub_nonneg.mpr hτ_mem.2) _
    have h4rpow : 0 ≤ 4 * (t - τ) ^ (s' - 1) := mul_nonneg (by norm_num) hnonneg_rpow
    rw [Real.norm_of_nonneg (mul_nonneg h4rpow (sq_nonneg _))]
    have hsq_le : (weight s k * ‖fk k τ‖) ^ 2 ≤ M ^ 2 := by
      nlinarith [mul_nonneg (weight_pos s k).le (norm_nonneg (fk k τ))]
    calc 4 * (t - τ) ^ (s' - 1) * (weight s k * ‖fk k τ‖) ^ 2
        ≤ 4 * (t - τ) ^ (s' - 1) * M ^ 2 := mul_le_mul_of_nonneg_left hsq_le h4rpow
      _ = 4 * M ^ 2 * (t - τ) ^ (s' - 1) := by ring
  have hlhs_k_int : IntervalIntegrable
      (fun τ => ((weight 2 k) ^ 2 / (k : ℝ) ^ 2) *
        (Real.exp (-(k : ℝ) ^ 2 * (t - τ)) * ‖fk k τ‖ ^ 2)) volume 0 t :=
    hexp_f2_int.const_mul _
  have hint_le : ∫ τ in (0 : ℝ)..t,
        ((weight 2 k) ^ 2 / (k : ℝ) ^ 2) *
          (Real.exp (-(k : ℝ) ^ 2 * (t - τ)) * ‖fk k τ‖ ^ 2) ≤
      ∫ τ in (0 : ℝ)..t, 4 * (t - τ) ^ (s' - 1) * (weight s k * ‖fk k τ‖) ^ 2 := by
    rw [intervalIntegral.integral_of_le ht_pos.le, intervalIntegral.integral_of_le ht_pos.le]
    refine integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp hlhs_k_int)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp hrhs_k_int) ?_
    have hae_ioo : ∀ᵐ τ ∂volume.restrict (Ioc (0 : ℝ) t), τ ∈ Ioo (0 : ℝ) t := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hae_ne : ∀ᵐ τ ∂volume, τ ≠ t := by
        rw [ae_iff]; simp
      filter_upwards [hae_ne] with τ hne hτ
      exact ⟨hτ.1, lt_of_le_of_ne hτ.2 hne⟩
    filter_upwards [hae_ioo] with τ hτ
    exact hpt τ hτ
  calc (weight 2 k * ‖∫ τ in (0 : ℝ)..t,
          Complex.exp ((-(k : ℝ) ^ 2 * (t - τ) : ℝ) : ℂ) * fk k τ‖) ^ 2
      = (weight 2 k) ^ 2 * ‖∫ τ in (0 : ℝ)..t,
          Complex.exp ((-(k : ℝ) ^ 2 * (t - τ) : ℝ) : ℂ) * fk k τ‖ ^ 2 := by ring
    _ ≤ (weight 2 k) ^ 2 * ((1 / (k : ℝ) ^ 2) *
          ∫ τ in (0 : ℝ)..t, Real.exp (-(k : ℝ) ^ 2 * (t - τ)) * ‖fk k τ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hI_sq (sq_nonneg _)
    _ = ∫ τ in (0 : ℝ)..t,
          ((weight 2 k) ^ 2 / (k : ℝ) ^ 2) *
            (Real.exp (-(k : ℝ) ^ 2 * (t - τ)) * ‖fk k τ‖ ^ 2) := by
        rw [intervalIntegral.integral_const_mul]; ring
    _ ≤ ∫ τ in (0 : ℝ)..t, 4 * (t - τ) ^ (s' - 1) * (weight s k * ‖fk k τ‖) ^ 2 := hint_le

/-- Uniform finite-sum H^2 estimate on the Duhamel forcing integrals. -/
private lemma duhamel_forcing_sum_bound {T s s' M : ℝ} {Vf : ℝ → CoeffSpace}
    {fk : ℤ → ℝ → ℂ}
    (hT : 0 ≤ T) (hs'_pos : 0 < s') (hs'_le1 : s' ≤ 1) (hs'_le_s : s' ≤ s)
    (hM0 : 0 ≤ M)
    (hVf_bound : ∀ᵐ τ ∂timeMeasure T, ‖Vf τ‖ ≤ M)
    (hfk_def : ∀ k τ, fk k τ = ((weight s k)⁻¹ : ℝ) • Vf τ k)
    (hfk_meas : ∀ k, AEStronglyMeasurable (fk k) (timeMeasure T))
    (hfk_bound : ∀ k, ∀ᵐ τ ∂timeMeasure T, ‖fk k τ‖ ≤ M)
    (hfk_int : ∀ k, IntervalIntegrable (fk k) volume 0 T)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (S : Finset ℤ) :
    ∑ k ∈ S, (weight 2 k * ‖∫ τ in (0 : ℝ)..t,
        Complex.exp ((-(k : ℝ) ^ 2 * (t - τ) : ℝ) : ℂ) * fk k τ‖) ^ 2 ≤
      (T * M) ^ 2 + 4 * M ^ 2 * (T ^ s' / s') := by
  have hμ_le : volume.restrict (Ioc (0 : ℝ) t) ≤ timeMeasure T :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl
  -- Mode 0 bound
  have hI0 : (weight 2 0 * ‖∫ τ in (0 : ℝ)..t,
      Complex.exp ((-((0 : ℤ) : ℝ) ^ 2 * (t - τ) : ℝ) : ℂ) * fk 0 τ‖) ^ 2 ≤ (T * M) ^ 2 := by
    rw [weight_two]
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, one_mul, neg_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero]
    have hnorm_le : ‖∫ τ in (0 : ℝ)..t, fk 0 τ‖ ≤ T * M := by
      rw [intervalIntegral.integral_of_le ht.1]
      have h1 : ‖∫ τ in Ioc (0 : ℝ) t, fk 0 τ‖ ≤ ∫ τ in Ioc (0 : ℝ) t, ‖fk 0 τ‖ :=
        norm_integral_le_integral_norm _
      have hfk0_int : IntegrableOn (fun τ => ‖fk 0 τ‖) (Ioc 0 t) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
          ((hfk_int 0).mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht)))).norm
      have hconst_int : IntegrableOn (fun _ => M) (Ioc 0 t) volume :=
        integrableOn_const (by simp)
      have h2 : ∫ τ in Ioc (0 : ℝ) t, ‖fk 0 τ‖ ≤ ∫ τ in Ioc (0 : ℝ) t, M :=
        integral_mono_ae hfk0_int hconst_int (ae_mono hμ_le (hfk_bound 0))
      have h3 : ∫ τ in Ioc (0 : ℝ) t, M = t * M := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le ht.1, sub_zero, smul_eq_mul]
      calc ‖∫ τ in Ioc (0 : ℝ) t, fk 0 τ‖ ≤ t * M := by linarith
        _ ≤ T * M := mul_le_mul_of_nonneg_right ht.2 hM0
    nlinarith [norm_nonneg (∫ τ in (0 : ℝ)..t, fk 0 τ), mul_nonneg hT hM0]
  -- Nonzero modes bound
  have hInz : ∑ k ∈ S.erase 0, (weight 2 k * ‖∫ τ in (0 : ℝ)..t,
      Complex.exp ((-(k : ℝ) ^ 2 * (t - τ) : ℝ) : ℂ) * fk k τ‖) ^ 2 ≤
      4 * M ^ 2 * (T ^ s' / s') := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hz : ∀ k ∈ S.erase 0, (weight 2 k * ‖∫ τ in (0 : ℝ)..0,
          Complex.exp ((-(k : ℝ) ^ 2 * (0 - τ) : ℝ) : ℂ) * fk k τ‖) ^ 2 = 0 := by
        intro k _; simp
      rw [Finset.sum_eq_zero hz]
      positivity
    have hsing_int : IntervalIntegrable (fun τ : ℝ => (t - τ) ^ (s' - 1)) volume 0 t := by
      have h1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
        (by linarith : -1 < s' - 1)).comp_sub_left t
      simpa [sub_zero, sub_self] using h1.symm
    have hsing_val : ∫ τ in (0 : ℝ)..t, (t - τ) ^ (s' - 1) = t ^ s' / s' := by
      rw [intervalIntegral.integral_comp_sub_left (fun u => u ^ (s' - 1)) t, sub_self, sub_zero,
        integral_rpow (Or.inl (by linarith : -1 < s' - 1))]
      have h1 : s' - 1 + 1 = s' := by ring
      rw [h1, Real.zero_rpow hs'_pos.ne', sub_zero]
    have hterm_int : ∀ k ∈ S.erase 0, IntervalIntegrable
        (fun τ => 4 * (t - τ) ^ (s' - 1) * (weight s k * ‖fk k τ‖) ^ 2) volume 0 t := by
      intro k _
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le]
      have hdom : IntegrableOn (fun τ => 4 * M ^ 2 * (t - τ) ^ (s' - 1)) (Ioc 0 t) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp hsing_int).const_mul (4 * M ^ 2)
      have hmeas : AEStronglyMeasurable
          (fun τ => 4 * (t - τ) ^ (s' - 1) * (weight s k * ‖fk k τ‖) ^ 2)
          (volume.restrict (Ioc 0 t)) :=
        ((((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp hsing_int).aestronglyMeasurable).const_mul 4).mul
          ((((hfk_meas k).mono_measure hμ_le).norm.const_mul (weight s k)).pow 2)
      refine hdom.mono' hmeas ?_
      filter_upwards [ae_mono hμ_le hVf_bound, ae_restrict_mem measurableSet_Ioc] with τ hτ_M hτ_mem
      have hwk_le : weight s k * ‖fk k τ‖ ≤ M := by
        rw [hfk_def k τ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos s k).le),
          ← mul_assoc, mul_inv_cancel₀ (weight_pos s k).ne', one_mul]
        exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (Vf τ) k).trans hτ_M
      have hnonneg_rpow : 0 ≤ (t - τ) ^ (s' - 1) :=
        Real.rpow_nonneg (sub_nonneg.mpr hτ_mem.2) _
      have h4rpow : 0 ≤ 4 * (t - τ) ^ (s' - 1) := mul_nonneg (by norm_num) hnonneg_rpow
      rw [Real.norm_of_nonneg (mul_nonneg h4rpow (sq_nonneg _))]
      have hsq_le : (weight s k * ‖fk k τ‖) ^ 2 ≤ M ^ 2 := by
        nlinarith [mul_nonneg (weight_pos s k).le (norm_nonneg (fk k τ))]
      calc 4 * (t - τ) ^ (s' - 1) * (weight s k * ‖fk k τ‖) ^ 2
          ≤ 4 * (t - τ) ^ (s' - 1) * M ^ 2 := mul_le_mul_of_nonneg_left hsq_le h4rpow
        _ = 4 * M ^ 2 * (t - τ) ^ (s' - 1) := by ring
    have hsum_int : ∫ τ in (0 : ℝ)..t,
          ∑ k ∈ S.erase 0, 4 * (t - τ) ^ (s' - 1) * (weight s k * ‖fk k τ‖) ^ 2 ≤
        ∫ τ in (0 : ℝ)..t, 4 * M ^ 2 * (t - τ) ^ (s' - 1) := by
      rw [intervalIntegral.integral_of_le ht_pos.le, intervalIntegral.integral_of_le ht_pos.le]
      have hint_lhs : IntegrableOn
          (fun τ => ∑ k ∈ S.erase 0, 4 * (t - τ) ^ (s' - 1) * (weight s k * ‖fk k τ‖) ^ 2)
          (Ioc 0 t) volume :=
        integrable_finsetSum (S.erase 0) (fun k hk =>
          (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp (hterm_int k hk))
      have hint_rhs : IntegrableOn (fun τ => 4 * M ^ 2 * (t - τ) ^ (s' - 1)) (Ioc 0 t) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp hsing_int).const_mul (4 * M ^ 2)
      refine integral_mono_ae hint_lhs hint_rhs ?_
      filter_upwards [ae_mono hμ_le hVf_bound, ae_restrict_mem measurableSet_Ioc] with τ hτ_M hτ_mem
      rw [← Finset.mul_sum]
      have hsum_V : ∑ k ∈ S.erase 0, (weight s k * ‖fk k τ‖) ^ 2 ≤ M ^ 2 := by
        have hcoord : ∀ k : ℤ, (weight s k * ‖fk k τ‖) ^ 2 = ‖Vf τ k‖ ^ (2 : ℝ) := by
          intro k
          rw [hfk_def k τ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos s k).le),
            ← mul_assoc, mul_inv_cancel₀ (weight_pos s k).ne', one_mul]
          norm_cast
        simp_rw [hcoord]
        have hle_tsum : ∑ k ∈ S.erase 0, ‖Vf τ k‖ ^ (2 : ℝ) ≤ ∑' k : ℤ, ‖Vf τ k‖ ^ (2 : ℝ) := by
          have hsumm : Summable (fun k : ℤ => ‖Vf τ k‖ ^ (2 : ℝ)) := by
            simpa using (lp.memℓp (Vf τ)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          exact hsumm.sum_le_tsum (S.erase 0) (fun k _ => Real.rpow_nonneg (norm_nonneg _) _)
        have htsum_eq : ∑' k : ℤ, ‖Vf τ k‖ ^ (2 : ℝ) = ‖Vf τ‖ ^ 2 := by
          have := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (Vf τ)
          simpa using this.symm
        rw [htsum_eq] at hle_tsum
        calc ∑ k ∈ S.erase 0, ‖Vf τ k‖ ^ (2 : ℝ) ≤ ‖Vf τ‖ ^ 2 := hle_tsum
          _ ≤ M ^ 2 := by nlinarith [norm_nonneg (Vf τ)]
      have hnonneg_rpow : 0 ≤ (t - τ) ^ (s' - 1) :=
        Real.rpow_nonneg (sub_nonneg.mpr hτ_mem.2) _
      have h4rpow : 0 ≤ 4 * (t - τ) ^ (s' - 1) := mul_nonneg (by norm_num) hnonneg_rpow
      calc 4 * (t - τ) ^ (s' - 1) * ∑ k ∈ S.erase 0, (weight s k * ‖fk k τ‖) ^ 2
          ≤ 4 * (t - τ) ^ (s' - 1) * M ^ 2 := mul_le_mul_of_nonneg_left hsum_V h4rpow
        _ = 4 * M ^ 2 * (t - τ) ^ (s' - 1) := by ring
    calc ∑ k ∈ S.erase 0, (weight 2 k * ‖∫ τ in (0 : ℝ)..t,
            Complex.exp ((-(k : ℝ) ^ 2 * (t - τ) : ℝ) : ℂ) * fk k τ‖) ^ 2
        ≤ ∑ k ∈ S.erase 0, ∫ τ in (0 : ℝ)..t,
            4 * (t - τ) ^ (s' - 1) * (weight s k * ‖fk k τ‖) ^ 2 :=
          Finset.sum_le_sum (fun k hk => duhamel_nonzero_mode_bound hT hs'_pos hs'_le1 hs'_le_s hM0
            ht_pos ht.2 (Finset.ne_of_mem_erase hk) hVf_bound (hfk_def k) (hfk_meas k)
            (hfk_bound k) (hfk_int k))
      _ = ∫ τ in (0 : ℝ)..t,
            ∑ k ∈ S.erase 0, 4 * (t - τ) ^ (s' - 1) * (weight s k * ‖fk k τ‖) ^ 2 :=
          (intervalIntegral.integral_finsetSum hterm_int).symm
      _ ≤ ∫ τ in (0 : ℝ)..t, 4 * M ^ 2 * (t - τ) ^ (s' - 1) := hsum_int
      _ = 4 * M ^ 2 * (t ^ s' / s') := by
          rw [intervalIntegral.integral_const_mul, hsing_val]
      _ ≤ 4 * M ^ 2 * (T ^ s' / s') := by
          gcongr
          exact ht.2
  by_cases h0 : (0 : ℤ) ∈ S
  · rw [← Finset.add_sum_erase S _ h0]
    exact add_le_add hI0 hInz
  · rw [Finset.erase_eq_of_notMem h0] at hInz
    linarith [sq_nonneg (T * M)]

/-- Main heat-equation regularity theorem on the circle. -/
private theorem main_proof :
    ∀ (T s : ℝ), 0 ≤ T → 0 < s →
    ∀ (g : ℝ → ℂ), Function.Periodic g period → ContDiff ℝ ∞ g →
    ∀ (u f : ℝ → CircleL1), SolvesHeat T g u f →
    InftySobolev T s f → InftySobolev T 2 u := by
  intro T s hT hs g hgp hgc u f hheat hf
  -- Handle T = 0 trivially since timeMeasure 0 = 0
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · refine ⟨fun _ => 0, MemLp.zero', ?_⟩
    have hzero : timeMeasure 0 = 0 := by
      unfold timeMeasure
      rw [Set.Icc_self, Measure.restrict_eq_zero, Real.volume_singleton]
    rw [hzero]
    simp
  -- Unpack InftySobolev T s f
  rcases hf with ⟨Vf, hVf_lp, hVf_eq⟩
  have hM_lt : eLpNormEssSup Vf (timeMeasure T) < ⊤ := by
    simpa [eLpNorm, eLpNorm'] using hVf_lp.eLpNorm_lt_top
  let M : ℝ := (eLpNormEssSup Vf (timeMeasure T)).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hVf_bound : ∀ᵐ t ∂timeMeasure T, ‖Vf t‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := Vf) (μ := timeMeasure T)] with t ht
    have hfin : ‖Vf t‖ₑ ≤ eLpNormEssSup Vf (timeMeasure T) := ht
    have := ENNReal.toReal_mono hM_lt.ne hfin
    simpa [M] using this
  -- Measurable, bounded forcing mode functions fk k t = (weight s k)⁻¹ • Vf t k
  let evalK : ℤ → (CoeffSpace →L[ℂ] ℂ) := fun k =>
    LinearMap.mkContinuous
      { toFun := fun v => v k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun v => by
        rw [one_mul]
        exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) v k)
  let fk : ℤ → ℝ → ℂ := fun k t => ((weight s k)⁻¹ : ℝ) • Vf t k
  have hfk_def : ∀ k t, fk k t = ((weight s k)⁻¹ : ℝ) • Vf t k := fun _ _ => rfl
  have hfk_meas : ∀ k : ℤ, AEStronglyMeasurable (fk k) (timeMeasure T) := fun k =>
    ((continuous_const_smul ((weight s k)⁻¹ : ℝ)).comp (evalK k).continuous).comp_aestronglyMeasurable
      hVf_lp.aestronglyMeasurable
  have hfk_bound : ∀ k : ℤ, ∀ᵐ t ∂timeMeasure T, ‖fk k t‖ ≤ M := by
    intro k
    filter_upwards [hVf_bound] with t ht
    dsimp only [fk]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos s k).le)]
    have hw1 : 1 ≤ weight s k := weight_ge_one hs.le k
    have hinv : (weight s k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
    have hvk : ‖Vf t k‖ ≤ ‖Vf t‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (Vf t) k
    calc (weight s k)⁻¹ * ‖Vf t k‖ ≤ 1 * M :=
          mul_le_mul hinv (hvk.trans ht) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  have hfk_int : ∀ k : ℤ, IntervalIntegrable (fk k) volume 0 T := by
    intro k
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hμ_le : volume.restrict (Ioc (0 : ℝ) T) ≤ timeMeasure T :=
      Measure.restrict_mono Ioc_subset_Icc_self le_rfl
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) := ⟨by simp⟩
    refine (integrable_const M).mono' ((hfk_meas k).mono_measure hμ_le)
      (ae_mono hμ_le (hfk_bound k))
  have hfk_eq : ∀ k : ℤ, ∀ᵐ t ∂timeMeasure T, fk k t = coeff (f t) k := by
    intro k
    filter_upwards [hVf_eq] with t ht
    dsimp only [fk]
    rw [ht k, inv_smul_smul₀ (weight_pos s k).ne']
  obtain ⟨Cg, hCg0, hCg⟩ := initial_h2_bound g hgp hgc
  -- Continuous Duhamel mode trajectories z k t
  let z : ℤ → ℝ → ℂ := fun k t =>
    Complex.exp (-(((k : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
      (pairing g (testFn k) +
        ∫ τ in (0 : ℝ)..t, Complex.exp ((((k : ℝ) ^ 2 : ℝ) : ℂ) * (τ : ℂ)) * fk k τ)
  have hz_cont : ∀ k : ℤ, ContinuousOn (z k) (Icc 0 T) := by
    intro k
    have hcont_exp1 : Continuous (fun t : ℝ => Complex.exp (-(((k : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hcont_exp2 : Continuous (fun τ : ℝ => Complex.exp ((((k : ℝ) ^ 2 : ℝ) : ℂ) * (τ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hint_ef : IntervalIntegrable
        (fun τ => Complex.exp ((((k : ℝ) ^ 2 : ℝ) : ℂ) * (τ : ℂ)) * fk k τ) volume 0 T :=
      (hfk_int k).continuousOn_mul hcont_exp2.continuousOn
    exact hcont_exp1.continuousOn.mul (continuousOn_const.add (continuousOn_primitive_Icc hT hint_ef))
  -- Almost-everywhere Duhamel representation for all modes k : ℤ
  have hduhamel_all : ∀ᵐ t ∂timeMeasure T, ∀ k : ℤ, coeff (u t) k = z k t := by
    rw [ae_all_iff]
    intro k
    obtain ⟨hrhs_int, hweak⟩ := hheat (testFn k) (testFn_periodic k) (testFn_contDiff k)
    set rhs := fun t => pairing (angular (u t)) (deriv (deriv (testFn k))) +
      pairing (angular (f t)) (testFn k)
    have hrhs_ae : ∀ᵐ τ ∂timeMeasure T,
        rhs τ = -((((k : ℝ) ^ 2 : ℝ) : ℂ)) * coeff (u τ) k + fk k τ := by
      filter_upwards [hfk_eq k] with τ hτ
      dsimp only [rhs]
      rw [pairing_angular_deriv_deriv_testFn, pairing_angular_testFn, hτ]
      push_cast
      rfl
    have hy0_ae : ∀ᵐ t ∂timeMeasure T,
        coeff (u t) k = pairing g (testFn k) + ∫ τ in (0 : ℝ)..t, rhs τ := by
      filter_upwards [hweak] with t ht
      rw [← pairing_angular_testFn (u t) k]
      exact ht
    have hduh := duhamel_formula hT (pairing g (testFn k)) hrhs_int (hfk_int k) hrhs_ae hy0_ae
    filter_upwards [hy0_ae, ae_restrict_mem measurableSet_Icc] with t ht ht_mem
    rw [ht]
    exact hduh t ht_mem
  -- Uniform finite-sum H^2 bound on z k t
  let s' : ℝ := min s 1
  have hs'_pos : 0 < s' := lt_min hs zero_lt_one
  have hs'_le1 : s' ≤ 1 := min_le_right s 1
  have hs'_le_s : s' ≤ s := min_le_left s 1
  let Ctot : ℝ := 2 * Cg + 2 * (T * M) ^ 2 + 8 * M ^ 2 * (T ^ s' / s')
  have hfin_bound : ∀ t ∈ Icc (0 : ℝ) T, ∀ S : Finset ℤ,
      ∑ k ∈ S, ‖weight 2 k • z k t‖ ^ 2 ≤ Ctot := by
    intro t ht S
    let I : ℤ → ℂ := fun k =>
      ∫ τ in (0 : ℝ)..t, Complex.exp ((-(k : ℝ) ^ 2 * (t - τ) : ℝ) : ℂ) * fk k τ
    have hz_split : ∀ k : ℤ,
        z k t = pairing g (testFn k) * Complex.exp ((-(k : ℝ) ^ 2 * t : ℝ) : ℂ) + I k := by
      intro k
      dsimp only [z, I]
      rw [mul_add, ← intervalIntegral.integral_const_mul]
      congr 1
      · push_cast; ring
      · congr 1; ext τ
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
    have hterm_split : ∀ k : ℤ,
        ‖weight 2 k • z k t‖ ^ 2 ≤
          2 * (weight 2 k * ‖pairing g (testFn k)‖) ^ 2 + 2 * (weight 2 k * ‖I k‖) ^ 2 := by
      intro k
      rw [norm_smul, Real.norm_of_nonneg (weight_pos 2 k).le, hz_split k]
      have hexp_le : ‖Complex.exp ((-(k : ℝ) ^ 2 * t : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_exp_ofReal]
        exact Real.exp_le_one_iff.mpr (by nlinarith [ht.1, sq_nonneg (k : ℝ)])
      have htri : ‖pairing g (testFn k) * Complex.exp ((-(k : ℝ) ^ 2 * t : ℝ) : ℂ) + I k‖ ≤
          ‖pairing g (testFn k)‖ + ‖I k‖ := by
        calc ‖pairing g (testFn k) * Complex.exp ((-(k : ℝ) ^ 2 * t : ℝ) : ℂ) + I k‖
            ≤ ‖pairing g (testFn k) * Complex.exp ((-(k : ℝ) ^ 2 * t : ℝ) : ℂ)‖ + ‖I k‖ :=
              norm_add_le _ _
          _ = ‖pairing g (testFn k)‖ * ‖Complex.exp ((-(k : ℝ) ^ 2 * t : ℝ) : ℂ)‖ + ‖I k‖ := by
              rw [norm_mul]
          _ ≤ ‖pairing g (testFn k)‖ * 1 + ‖I k‖ := by gcongr
          _ = ‖pairing g (testFn k)‖ + ‖I k‖ := by rw [mul_one]
      have hmul : weight 2 k *
          ‖pairing g (testFn k) * Complex.exp ((-(k : ℝ) ^ 2 * t : ℝ) : ℂ) + I k‖ ≤
          weight 2 k * ‖pairing g (testFn k)‖ + weight 2 k * ‖I k‖ := by
        have := mul_le_mul_of_nonneg_left htri (weight_pos 2 k).le
        linarith
      have hsq : (weight 2 k *
          ‖pairing g (testFn k) * Complex.exp ((-(k : ℝ) ^ 2 * t : ℝ) : ℂ) + I k‖) ^ 2 ≤
          (weight 2 k * ‖pairing g (testFn k)‖ + weight 2 k * ‖I k‖) ^ 2 := by
        nlinarith [mul_nonneg (weight_pos 2 k).le (norm_nonneg
          (pairing g (testFn k) * Complex.exp ((-(k : ℝ) ^ 2 * t : ℝ) : ℂ) + I k))]
      nlinarith [sq_nonneg (weight 2 k * ‖pairing g (testFn k)‖ - weight 2 k * ‖I k‖)]
    have hinit_sum : ∑ k ∈ S, 2 * (weight 2 k * ‖pairing g (testFn k)‖) ^ 2 ≤ 2 * Cg := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hCg S) (by positivity)
    have hforce_sum : ∑ k ∈ S, 2 * (weight 2 k * ‖I k‖) ^ 2 ≤
        2 * (T * M) ^ 2 + 8 * M ^ 2 * (T ^ s' / s') := by
      rw [← Finset.mul_sum]
      have h1 := duhamel_forcing_sum_bound hT hs'_pos hs'_le1 hs'_le_s hM0
        hVf_bound hfk_def hfk_meas hfk_bound hfk_int t ht S
      linarith
    calc ∑ k ∈ S, ‖weight 2 k • z k t‖ ^ 2
        ≤ ∑ k ∈ S, (2 * (weight 2 k * ‖pairing g (testFn k)‖) ^ 2 +
            2 * (weight 2 k * ‖I k‖) ^ 2) := Finset.sum_le_sum (fun k _ => hterm_split k)
      _ = (∑ k ∈ S, 2 * (weight 2 k * ‖pairing g (testFn k)‖) ^ 2) +
          (∑ k ∈ S, 2 * (weight 2 k * ‖I k‖) ^ 2) := Finset.sum_add_distrib
      _ ≤ 2 * Cg + (2 * (T * M) ^ 2 + 8 * M ^ 2 * (T ^ s' / s')) := add_le_add hinit_sum hforce_sum
      _ = Ctot := by dsimp only [Ctot]; ring
  -- Construct Vu : ℝ → CoeffSpace
  have hmemℓp : ∀ t ∈ Icc (0 : ℝ) T, Memℓp (fun k => weight 2 k • z k t) 2 := by
    intro t ht
    refine memℓp_gen' (C := Ctot) (fun S => ?_)
    have h := hfin_bound t ht S
    simpa using h
  let Vu : ℝ → CoeffSpace := fun t =>
    if ht : t ∈ Icc (0 : ℝ) T then ⟨fun k => weight 2 k • z k t, hmemℓp t ht⟩ else 0
  have hVu_bound : ∀ t ∈ Icc (0 : ℝ) T, ‖Vu t‖ ≤ Real.sqrt Ctot := by
    intro t ht
    have hsq : ‖Vu t‖ ^ 2 ≤ Ctot := by
      have htsum := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (Vu t)
      have hsumm : Summable (fun k : ℤ => ‖Vu t k‖ ^ (2 : ℝ)) := by
        simpa using (lp.memℓp (Vu t)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      have hle : ∑' k : ℤ, ‖Vu t k‖ ^ (2 : ℝ) ≤ Ctot := by
        refine le_of_tendsto hsumm.hasSum (Filter.Eventually.of_forall fun S => ?_)
        have h := hfin_bound t ht S
        have hVu_k : ∀ k : ℤ, ‖Vu t k‖ ^ (2 : ℝ) = ‖weight 2 k • z k t‖ ^ 2 := by
          intro k
          simp only [Vu, dif_pos ht]
          norm_cast
        simpa [hVu_k] using h
      have hnorm2 : ‖Vu t‖ ^ 2 = ∑' k : ℤ, ‖Vu t k‖ ^ (2 : ℝ) := by
        simpa using htsum
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  let VuN : ℕ → ℝ → CoeffSpace := fun N t =>
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), lp.single 2 k (weight 2 k • z k t)
  have hVuN_meas : ∀ N : ℕ, AEStronglyMeasurable (VuN N) (timeMeasure T) := by
    intro N
    have hcont : ContinuousOn (VuN N) (Icc 0 T) := by
      refine continuousOn_finsetSum _ (fun k _ => ?_)
      have h1 : ContinuousOn (fun t => weight 2 k • z k t) (Icc 0 T) :=
        (hz_cont k).const_smul (weight 2 k)
      exact (lp.isometry_single (p := 2) k).continuous.comp_continuousOn h1
    exact hcont.aestronglyMeasurable measurableSet_Icc
  have hVu_tendsto : ∀ t ∈ Icc (0 : ℝ) T, Tendsto (fun N => VuN N t) atTop (nhds (Vu t)) := by
    intro t ht
    have hhas : HasSum (fun k : ℤ => lp.single 2 k (Vu t k)) (Vu t) :=
      lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Vu t)
    have hco : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro S
      refine ⟨S.sup Int.natAbs, fun N hN k hk => ?_⟩
      rw [Finset.mem_Icc]
      have habs : k.natAbs ≤ N := (Finset.le_sup hk).trans hN
      have h1 : -(N : ℤ) ≤ k := by omega
      have h2 : k ≤ (N : ℤ) := by omega
      exact ⟨h1, h2⟩
    have hcomp := hhas.comp hco
    have heq : (fun N : ℕ => VuN N t) =
        fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), lp.single 2 k (Vu t k) := by
      funext N
      dsimp only [VuN]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      congr 1
      simp only [Vu, dif_pos ht]
    rw [heq]
    exact hcomp
  have hVu_meas : AEStronglyMeasurable Vu (timeMeasure T) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop hVuN_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hVu_tendsto t ht
  have hVu_lp : MemLp Vu ⊤ (timeMeasure T) := by
    refine memLp_top_of_bound hVu_meas (Real.sqrt Ctot) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hVu_bound t ht
  refine ⟨Vu, hVu_lp, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hduhamel_all] with t ht hduh k
  simp only [Vu, dif_pos ht, hduh k]

end

end OMA_Proof_mo_103541

theorem OMA.solution : type_of% @OMA.S_mo_103541.main :=
  OMA_Proof_mo_103541.main_proof
