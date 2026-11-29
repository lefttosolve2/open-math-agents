import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import InfoTheory.Solutions.PoissonCapacityProof.GaussianObstruction

open Complex MeasureTheory TopologicalSpace Filter Asymptotics
open scoped BigOperators FourierTransform Real Topology

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

/-- Finite Bessel inequality for positive integer frequencies, with the mean removed. -/
theorem sum_pos_fourierCoeff_sq_le (f : C(UnitAddCircle, ℂ)) (N : ℕ) :
    (∑ j ∈ Finset.range N, ‖fourierCoeff f (j + 1 : ℕ)‖ ^ 2) ≤
      ∫ u : UnitAddCircle, ‖f u - 1‖ ^ 2 ∂AddCircle.haarAddCircle := by
  let g : C(UnitAddCircle, ℂ) := f - 1
  let G := ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ g
  have hsum := hasSum_sq_fourierCoeff G
  have hcoeff (j : ℕ) :
      fourierCoeff G (j + 1 : ℕ) = fourierCoeff f (j + 1 : ℕ) := by
    have h₁ : Integrable (g : UnitAddCircle → ℂ) AddCircle.haarAddCircle :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h₂ : Integrable (fun _ : UnitAddCircle => (1 : ℂ)) AddCircle.haarAddCircle :=
      integrable_const _
    have hadd := congrFun (fourierCoeff.add h₁ h₂) ((j + 1 : ℕ) : ℤ)
    have hzero : fourierCoeff (fun _ : UnitAddCircle => (1 : ℂ)) (j + 1 : ℕ) = 0 := by
      rw [fourierCoeff_const]
      exact Pi.single_eq_of_ne (by exact_mod_cast (Nat.succ_ne_zero j)) _
    change fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ g) _ = _
    rw [fourierCoeff_toLp]
    change fourierCoeff ((g : UnitAddCircle → ℂ) + fun _ => (1 : ℂ)) _ = _ at hadd
    have hg : (⇑g + fun _ : UnitAddCircle => (1 : ℂ)) = ⇑f := by
      ext u
      simp [g]
    rw [hg, Pi.add_apply, hzero, add_zero] at hadd
    exact hadd.symm
  let idx : ℕ ↪ ℤ := ⟨fun j => (j + 1 : ℕ), by
    intro a b h
    exact Nat.succ.inj (Int.ofNat_inj.mp h)⟩
  calc
    _ = ∑ j ∈ (Finset.range N).map idx, ‖fourierCoeff G j‖ ^ 2 := by
      rw [Finset.sum_map]
      simp_rw [show ∀ j, idx j = ((j + 1 : ℕ) : ℤ) from fun _ => rfl, hcoeff]
    _ ≤ ∫ u : UnitAddCircle, ‖G u‖ ^ 2 ∂AddCircle.haarAddCircle := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum _ (fun j _ => sq_nonneg _)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle g]
        with u hu
      change ‖((ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ g) u)‖ ^ 2 = _
      rw [hu]
      simp [g]

/-- Gaussian density at physical scale `L`, expressed in unit-circle coordinates. -/
noncomputable def scaledGaussian (L z : ℝ) : C(ℝ, ℂ) :=
  ⟨fun x => (↑(L / Real.sqrt (2 * Real.pi)) : ℂ) *
    Complex.exp (↑(-((L * x - z) ^ 2) / 2 : ℝ) : ℂ), by fun_prop⟩

private theorem fourier_scaledGaussian_zero {L : ℝ} (hL : 0 < L) (ξ : ℝ) :
    𝓕 (scaledGaussian L 0 : ℝ → ℂ) ξ =
      (Real.exp (-2 * Real.pi ^ 2 * (ξ / L) ^ 2) : ℂ) := by
  let b : ℝ := L ^ 2 / (2 * Real.pi)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbC : 0 < (b : ℂ).re := by simpa using hb
  let f : ℝ → ℂ := fun x => Complex.exp (-Real.pi * (b : ℂ) * (x : ℂ) ^ 2)
  have hrepr : (scaledGaussian L 0 : ℝ → ℂ) =
      (↑(L / Real.sqrt (2 * Real.pi)) : ℂ) • f := by
    ext x
    simp only [scaledGaussian, ContinuousMap.coe_mk, sub_zero, Pi.smul_apply,
      smul_eq_mul, f]
    congr 2
    push_cast
    dsimp [b]
    push_cast
    field_simp [Real.pi_ne_zero]
  have htransform : ∀ g : ℝ → ℂ,
      (𝓕 g) = Fourier.fourierIntegral Real.fourierChar volume g := by
    intro g
    ext x
    rw [Real.fourier_real_eq, Fourier.fourierIntegral_def]
  rw [hrepr, htransform, Fourier.fourierIntegral_const_smul, ← htransform, fourier_gaussian_pi hbC]
  change (↑(L / Real.sqrt (2 * Real.pi)) : ℂ) *
      (1 / (b : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-Real.pi / (b : ℂ) * (ξ : ℂ) ^ 2)) = _
  have hpow : (b : ℂ) ^ (1 / 2 : ℂ) = (↑(L / Real.sqrt (2 * Real.pi)) : ℂ) := by
    have hr : b ^ (1 / 2 : ℝ) = L / Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_eq_rpow]
      dsimp [b]
      rw [Real.sqrt_div (sq_nonneg L), Real.sqrt_sq hL.le]
    simpa only [Complex.ofReal_cpow hb.le, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using congrArg ((↑) : ℝ → ℂ) hr
  have hnorm : (↑(L / Real.sqrt (2 * Real.pi)) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [hpow, ← mul_assoc, one_div, mul_inv_cancel₀ hnorm, one_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  dsimp [b]
  push_cast
  field_simp [hL.ne', Real.pi_ne_zero]

/-- Fourier transform of the translated Gaussian density in unit coordinates. -/
theorem fourier_scaledGaussian {L : ℝ} (hL : 0 < L) (z ξ : ℝ) :
    𝓕 (scaledGaussian L z : ℝ → ℂ) ξ =
      (Real.exp (-2 * Real.pi ^ 2 * (ξ / L) ^ 2) : ℂ) *
        Complex.exp (↑(-2 * Real.pi * (z / L) * ξ) * Complex.I) := by
  have hrepr : (scaledGaussian L z : ℝ → ℂ) =
      (scaledGaussian L 0 : ℝ → ℂ) ∘ (fun x : ℝ => x + -(z / L)) := by
    ext x
    simp only [scaledGaussian, ContinuousMap.coe_mk, Function.comp_apply, sub_zero]
    congr 4
    field_simp [hL.ne']
    ring
  have htransform (g : ℝ → ℂ) :
      (𝓕 g) = Fourier.fourierIntegral Real.fourierChar volume g := by
    ext x
    rw [Real.fourier_real_eq, Fourier.fourierIntegral_def]
  rw [hrepr, htransform, Fourier.fourierIntegral_comp_add_right, ← htransform]
  simp only [Real.fourierChar_apply, Circle.smul_def, smul_eq_mul]
  rw [fourier_scaledGaussian_zero hL, mul_comm (Complex.exp _)]
  congr 2
  push_cast
  ring

private theorem scaledGaussian_summable_restrict {L : ℝ} (hL : 0 < L) (z : ℝ)
    (K : Compacts ℝ) :
    Summable (fun n : ℤ => ‖((scaledGaussian L z).comp (ContinuousMap.addRight n)).restrict K‖) := by
  let a : ℂ := ↑(-L ^ 2 / 2 : ℝ)
  let b : ℂ := ↑(L * z : ℝ)
  let d : ℂ := ↑(-z ^ 2 / 2 : ℝ)
  have ha : a.re < 0 := by
    dsimp [a]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hL)) (by norm_num)
  have hform : (scaledGaussian L z : ℝ → ℂ) =
      fun x : ℝ => ((↑(L / Real.sqrt (2 * Real.pi)) : ℂ) * Complex.exp d) *
        Complex.exp (a * (x : ℂ) ^ 2 + b * (x : ℂ)) := by
    ext x
    simp only [scaledGaussian, ContinuousMap.coe_mk, mul_assoc, ← Complex.exp_add]
    congr 2
    dsimp [a, b, d]
    push_cast
    ring
  have hdecay : Asymptotics.IsBigO (cocompact ℝ) (scaledGaussian L z : ℝ → ℂ)
      (fun x : ℝ => |x| ^ (- (2 : ℝ))) := by
    rw [hform]
    exact (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact ha b (-2)).isBigO.const_mul_left _
  have h := isBigO_norm_restrict_cocompact (scaledGaussian L z) (by norm_num : 0 < (2 : ℝ))
    hdecay K
  exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : 1 < (2 : ℝ)))
    (h.comp_tendsto Int.tendsto_coe_cofinite)

theorem scaledGaussian_lattice_summable {L : ℝ} (hL : 0 < L) (z u : ℝ) :
    Summable (fun n : ℤ => scaledGaussian L z (u + n)) := by
  have hS := ContinuousMap.summable_of_locally_summable_norm
    (scaledGaussian_summable_restrict hL z)
  exact (ContinuousMap.hasSum_apply hS.hasSum u).summable

/-- Wrapped Gaussian density relative to uniform measure in unit-circle coordinates. -/
noncomputable def wrappedGaussian (L z : ℝ) : C(UnitAddCircle, ℂ) :=
  ⟨((scaledGaussian L z).periodic_tsum_comp_add_zsmul 1).lift,
    continuous_coinduced_dom.mpr (map_continuous _)⟩

theorem wrappedGaussian_eq_tsum {L : ℝ} (hL : 0 < L) (z u : ℝ) :
    wrappedGaussian L z (u : UnitAddCircle) =
      ∑' n : ℤ, scaledGaussian L z (u + n) := by
  have hS := ContinuousMap.summable_of_locally_summable_norm
    (scaledGaussian_summable_restrict hL z)
  change (((scaledGaussian L z).periodic_tsum_comp_add_zsmul 1).lift) (u : UnitAddCircle) = _
  rw [Function.Periodic.lift_coe]
  simpa only [zsmul_one, ContinuousMap.comp_apply, ContinuousMap.coe_addRight]
    using (ContinuousMap.tsum_apply hS u).symm

theorem wrappedGaussian_apply {L : ℝ} (hL : 0 < L) (z u : ℝ) :
    wrappedGaussian L z (u : UnitAddCircle) =
      ↑((L / Real.sqrt (2 * Real.pi)) *
        ∑' n : ℤ, Real.exp (-((L * u - (z + (n : ℝ) * L)) ^ 2) / 2)) := by
  let f : ℤ → ℝ := fun n => Real.exp (-((L * u - (z + (n : ℝ) * L)) ^ 2) / 2)
  let c : ℝ := L / Real.sqrt (2 * Real.pi)
  have hpoint (n : ℤ) : scaledGaussian L z (u + n) = (↑(c * f (-n)) : ℂ) := by
    change (c : ℂ) * Complex.exp ↑(-((L * (u + (n : ℝ)) - z) ^ 2) / 2 : ℝ) = _
    rw [Complex.ofReal_mul]
    dsimp [f]
    rw [Complex.ofReal_exp, Int.cast_neg]
    congr 4
    ring
  rw [wrappedGaussian_eq_tsum hL]
  simp_rw [hpoint]
  rw [← Complex.ofReal_tsum, tsum_mul_left]
  exact congrArg (fun a : ℝ => (↑(c * a) : ℂ)) ((Equiv.neg ℤ).tsum_eq f)

/-- Fourier coefficients of a wrapped Gaussian with a center in physical coordinates. -/
theorem fourierCoeff_wrappedGaussian {L : ℝ} (hL : 0 < L) (z : ℝ) (j : ℤ) :
    fourierCoeff (wrappedGaussian L z : UnitAddCircle → ℂ) j =
      (Real.exp (-2 * Real.pi ^ 2 * ((j : ℝ) / L) ^ 2) : ℂ) *
        Complex.exp (↑(-2 * Real.pi * (z / L) * (j : ℝ)) * Complex.I) := by
  change fourierCoeff (((scaledGaussian L z).periodic_tsum_comp_add_zsmul 1).lift) j = _
  rw [Real.fourierCoeff_tsum_comp_add (scaledGaussian_summable_restrict hL z),
    fourier_scaledGaussian hL]

/-- The relative density of the wrapped Gaussian mixture on the unit circle. -/
noncomputable def wrappedGaussianMixture {k : ℕ} (L : ℝ) (z w : Fin k → ℝ) :
    C(UnitAddCircle, ℂ) :=
  ∑ i, (w i : ℂ) • wrappedGaussian L (z i)

theorem wrappedGaussianMixture_apply {k : ℕ} {L : ℝ} (hL : 0 < L)
    (z w : Fin k → ℝ) (u : ℝ) :
    wrappedGaussianMixture L z w (u : UnitAddCircle) =
      ↑((L / Real.sqrt (2 * Real.pi)) *
        ∑ i, w i * ∑' n : ℤ, Real.exp (-((L * u - (z i + (n : ℝ) * L)) ^ 2) / 2)) := by
  simp only [wrappedGaussianMixture, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, wrappedGaussian_apply hL, Complex.ofReal_mul, Complex.ofReal_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The mixture coefficients factor into Gaussian damping and atomic circle modes. -/
theorem fourierCoeff_wrappedGaussianMixture {k : ℕ} {L : ℝ} (hL : 0 < L)
    (z w : Fin k → ℝ) (j : ℕ) :
    fourierCoeff (wrappedGaussianMixture L z w : UnitAddCircle → ℂ) (j : ℤ) =
      (Real.exp (-2 * Real.pi ^ 2 * ((j : ℝ) / L) ^ 2) : ℂ) *
        ∑ i, (w i : ℂ) * (Complex.exp (↑(-2 * Real.pi * (z i / L)) * Complex.I)) ^ j := by
  let f (i : Fin k) : UnitAddCircle → ℂ := fun u => (w i : ℂ) * wrappedGaussian L (z i) u
  have hform : (wrappedGaussianMixture L z w : UnitAddCircle → ℂ) = ∑ i, f i := by
    ext u
    simp only [wrappedGaussianMixture, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, Finset.sum_apply, f]
  have hf (i : Fin k) : Integrable (f i) AddCircle.haarAddCircle := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul (wrappedGaussian _ _).continuous
  rw [hform, fourierCoeff.sum _ _ (fun i _ => hf i), Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp [f]
  rw [fourierCoeff.const_mul, fourierCoeff_wrappedGaussian hL, ← Complex.exp_nat_mul]
  push_cast
  rw [mul_left_comm]
  congr 3
  ring

/-- The wrapped relative density integrates to the mass of the mixing weights. -/
theorem integral_wrappedGaussianMixture {k : ℕ} {L : ℝ} (hL : 0 < L)
    (z w : Fin k → ℝ) :
    (∫ u : UnitAddCircle, wrappedGaussianMixture L z w u ∂AddCircle.haarAddCircle) =
      ∑ i, (w i : ℂ) := by
  simpa [fourierCoeff, fourier_zero, -fourier_apply] using
    fourierCoeff_wrappedGaussianMixture hL z w 0

/-- A bounded number of centers per unit of physical width forces positive squared error. -/
theorem wrappedGaussianMixture_l2_lower {k : ℕ} {L B : ℝ} (hL : 0 < L)
    (z w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hk : (k : ℝ) ≤ B * L) :
    Real.exp (-2 * Real.pi ^ 2 * (3 * B) ^ 2) ^ 2 ≤
      ∫ u : UnitAddCircle, ‖wrappedGaussianMixture L z w u - 1‖ ^ 2
        ∂AddCircle.haarAddCircle := by
  let phase (i : Fin k) : ℂ := Complex.exp (↑(-2 * Real.pi * (z i / L)) * Complex.I)
  have hphase (i : Fin k) : ‖phase i‖ = 1 := by
    simp [phase, Complex.norm_exp, Complex.mul_re]
  have hlower :=
    gaussian_atomicMode_energy_lower phase w hphase hw hw₁
      (2 * Real.pi ^ 2) B L (by positivity) hL hk
  refine le_trans ?_ (sum_pos_fourierCoeff_sq_le (wrappedGaussianMixture L z w) (3 * k))
  simpa only [fourierCoeff_wrappedGaussianMixture hL, atomicMode, phase, neg_mul] using hlower

/-- A uniform upper bound on the relative density controls squared error by absolute error. -/
theorem integral_sq_le_integral_norm_of_uniform_bound (f : C(UnitAddCircle, ℂ)) {M : ℝ}
    (hM : ∀ u, ‖f u‖ ≤ M) :
    (∫ u : UnitAddCircle, ‖f u - 1‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (M + 1) * ∫ u : UnitAddCircle, ‖f u - 1‖ ∂AddCircle.haarAddCircle := by
  rw [← integral_const_mul]
  refine integral_mono ?_ ?_ (fun u => ?_)
  · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  · rw [sq]
    have h := norm_sub_le (f u) (1 : ℂ)
    have h₁ : ‖(1 : ℂ)‖ ≤ 1 := by simp
    have hb : ‖f u - 1‖ ≤ M + 1 := h.trans (add_le_add (hM u) h₁)
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
