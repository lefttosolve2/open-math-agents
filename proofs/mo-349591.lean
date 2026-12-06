import OMAStatements.S_mo_349591

namespace OMA.S_mo_349591

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate

/-- The anti-complex-linear part of the real differential is the coefficient
in the canonical frame multiplied by the standard antiholomorphic covector. -/
theorem dbar_covector (f : ℂ → ℂ) (z v : ℂ) :
    (fderiv ℝ f z v + Complex.I * fderiv ℝ f z (Complex.I * v)) / 2 =
      dbar f z * conj v := by
  let B := fderiv ℝ f z
  change (B v + Complex.I * B (Complex.I * v)) / 2 =
    ((B 1 + Complex.I * B Complex.I) / 2) * conj v
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im v).symm
  have hIv : Complex.I * v = (-v.im) • (1 : ℂ) + v.re • Complex.I := by
    conv_lhs => rw [hv]
    simp only [Complex.real_smul, mul_one, Complex.ofReal_neg]
    linear_combination (v.im : ℂ) * Complex.I_mul_I
  have hvB : B v = v.re • B 1 + v.im • B Complex.I := by
    conv_lhs => rw [hv]
    simp only [map_add, map_smul]
  have hIvB : B (Complex.I * v) = (-v.im) • B 1 + v.re • B Complex.I := by
    rw [hIv, map_add, map_smul, map_smul]
  have hconj : conj v = (v.re : ℂ) - (v.im : ℂ) * Complex.I := by
    simpa only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_eq_add_neg] using
      congrArg (starRingEnd ℂ) (Complex.re_add_im v).symm
  rw [hvB, hIvB, hconj]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  linear_combination ((v.im : ℂ) * B Complex.I / 2) * Complex.I_mul_I

private theorem weight_pos {z : ℂ} (hz : z ≠ 0) : 0 < weight z :=
  inv_pos.mpr (Complex.normSq_pos.mpr hz)

private theorem weight_smooth_at {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ⊤ weight z := by
  have hc : ContDiff ℝ ⊤ (Complex.normSq : ℂ → ℝ) := by
    change ContDiff ℝ ⊤ (fun x : ℂ => x.re * x.re + x.im * x.im)
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact hc.contDiffAt.inv (Complex.normSq_pos.mpr hz).ne'

private theorem weight_smooth : ContDiffOn ℝ ⊤ weight regular :=
  fun _ hz => (weight_smooth_at hz).contDiffWithinAt

private theorem complex_weight (z : ℂ) : (weight z : ℂ) = z⁻¹ * conj z⁻¹ := by
  rw [weight, Complex.ofReal_inv, ← Complex.mul_conj, mul_inv, map_inv₀]

private theorem conj_derivative {p : ℂ → ℂ} {z : ℂ}
    (hp : DifferentiableAt ℝ p z) (v : ℂ) :
    fderiv ℝ (fun x => conj (p x)) z v = conj (fderiv ℝ p z v) := by
  exact congrArg (fun D : ℂ →L[ℝ] ℂ => D v)
    (((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hp.hasFDerivAt).fderiv)

private theorem dbar_conj : dbar conj = fun _ => 1 := by
  funext z
  change (((fderiv ℝ (Complex.conjCLE : ℂ → ℂ) z) 1) +
     Complex.I * (fderiv ℝ (Complex.conjCLE : ℂ → ℂ) z) Complex.I) / 2 = 1
  rw [Complex.conjCLE.fderiv]
  simp [Complex.I_mul_I]

private theorem fderiv_complex_weight {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun x => (weight x : ℂ)) z v =
      z⁻¹ * conj (v * (-(z ^ 2)⁻¹)) + conj z⁻¹ * (v * (-(z ^ 2)⁻¹)) := by
  simp_rw [complex_weight]
  have hi := (hasFDerivAt_inv hz).restrictScalars ℝ
  have hj : DifferentiableAt ℝ (fun x : ℂ => conj x⁻¹) z :=
    (Complex.differentiable_conj z⁻¹).comp z hi.differentiableAt
  rw [fderiv_fun_mul hi.differentiableAt hj]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [conj_derivative hi.differentiableAt, hi.fderiv]
  rfl

private theorem reciprocal {z : ℂ} (hz : z ≠ 0) :
    weightedLaplace conj z = z⁻¹ := by
  rw [weightedLaplace, dbar_conj]
  simp only [weightedAdjoint, mul_one, dz, fderiv_complex_weight hz, one_mul, map_mul,
    Complex.conj_I]
  have hi := Complex.I_mul_I
  have hdz :
      (z⁻¹ * conj (-(z ^ 2)⁻¹) + conj z⁻¹ * -(z ^ 2)⁻¹ -
        Complex.I * (z⁻¹ * (-Complex.I * conj (-(z ^ 2)⁻¹)) +
          conj z⁻¹ * (Complex.I * -(z ^ 2)⁻¹))) / 2 =
        conj z⁻¹ * -(z ^ 2)⁻¹ := by
    linear_combination (z⁻¹ * conj (-(z ^ 2)⁻¹) - conj z⁻¹ * -(z ^ 2)⁻¹) / 2 * hi
  rw [hdz, complex_weight]
  have hj : conj z ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hz
  simp only [map_inv₀]
  field_simp

/-- The singular coefficient is of first order in the original section. -/
private theorem regular_laplace (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0)
    (hf : DifferentiableAt ℝ (dbar f) z) :
    weightedLaplace f z = -dz (dbar f) z + z⁻¹ * dbar f z := by
  let w : ℂ → ℂ := fun x => (weight x : ℂ)
  have hw : w z ≠ 0 := by
    change (weight z : ℂ) ≠ 0
    exact_mod_cast (weight_pos hz).ne'
  have hwd : DifferentiableAt ℝ w z :=
    Complex.ofRealCLM.differentiableAt.comp z ((weight_smooth_at hz).differentiableAt (by simp))
  have hprod : dz (fun x => w x * dbar f x) z =
      w z * dz (dbar f) z + dz w z * dbar f z := by
    rw [dz, fderiv_fun_mul hwd hf]
    simp only [dz, add_apply, smul_apply, smul_eq_mul]
    ring
  have hrec : -dz w z / w z = z⁻¹ := by
    simpa only [weightedLaplace, dbar_conj, weightedAdjoint, mul_one] using reciprocal hz
  change -(dz (fun x => w x * dbar f x) z) / w z = _
  rw [hprod, ← hrec]
  field_simp
  ring

private theorem nonextend :
    ¬ ∃ F : ℂ → ℂ, ContinuousAt F 0 ∧
      (∀ᶠ z in 𝓝[≠] (0 : ℂ), F z = weightedLaplace conj z) := by
  rintro ⟨F, hF, hagree⟩
  have hlim0 : Tendsto (fun z : ℂ => z * F z) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    have hh := (continuousAt_id.mul hF).continuousWithinAt (s := {0}ᶜ)
    change Tendsto (fun z : ℂ => z * F z) (𝓝[≠] (0 : ℂ)) (𝓝 (0 * F 0)) at hh
    simpa only [zero_mul] using hh
  have hlim1 : Tendsto (fun z : ℂ => z * F z) (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hagree, self_mem_nhdsWithin] with z hFz hz
    have hz' : z ≠ 0 := hz
    rw [hFz, reciprocal hz', mul_inv_cancel₀ hz']
  exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)

private theorem weighted_contDiff (g : ℂ → ℂ) (hg : IsTest g) :
    ContDiff ℝ 1 (fun z => (weight z : ℂ) * g z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have hconst : ContDiffAt ℝ 1 (fun _ : ℂ => (0 : ℂ)) 0 := contDiffAt_const
    apply hconst.congr_of_eventuallyEq
    have hzero : (tsupport g)ᶜ ∈ 𝓝 (0 : ℂ) := isClosed_closure.isOpen_compl.mem_nhds hg.2.2
    filter_upwards [hzero] with z hz
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  · simp_rw [complex_weight]
    have hInv : ContDiffAt ℝ 1 (fun x : ℂ => x⁻¹) z := contDiffAt_inv ℝ hz
    have hConj : ContDiffAt ℝ 1 (fun x : ℂ => conj x⁻¹) z :=
      Complex.conjCLE.contDiff.contDiffAt.comp z hInv
    exact (hInv.mul hConj).mul hg.1.contDiffAt

private theorem adjoint_pairing (f g : ℂ → ℂ) (hf : IsTest f) (hg : IsTest g) :
    (∫ z : ℂ, (weight z : ℂ) * dbar f z * conj (g z)) =
      ∫ z : ℂ, (weight z : ℂ) * f z * conj (weightedAdjoint g z) := by
  let p : ℂ → ℂ := fun z => (weight z : ℂ) * g z
  let q : ℂ → ℂ := fun z => conj (p z)
  have hp := weighted_contDiff g hg
  have hq : ContDiff ℝ 1 q := Complex.conjCLE.contDiff.comp hp
  have hpc : HasCompactSupport p := hg.2.1.mul_left
  have hqc : HasCompactSupport q := hpc.comp_left (map_zero _)
  have deriv_cont {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) (v : ℂ) :
      Continuous (fun z => fderiv ℝ u z v) :=
    (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have hleft (v : ℂ) : Integrable (fun z => q z * fderiv ℝ f z v) :=
    Continuous.integrable_of_hasCompactSupport (hq.continuous.mul (deriv_cont hf.1 v)) hqc.mul_right
  have hright (v : ℂ) : Integrable (fun z => fderiv ℝ q z v * f z) :=
    Continuous.integrable_of_hasCompactSupport ((deriv_cont hq v).mul hf.1.continuous)
      hf.2.1.mul_left
  have hprod : Integrable (fun z => q z * f z) :=
    Continuous.integrable_of_hasCompactSupport (hq.continuous.mul hf.1.continuous) hqc.mul_right
  have ibp (v : ℂ) :
      (∫ z : ℂ, q z * fderiv ℝ f z v) = - ∫ z : ℂ, fderiv ℝ q z v * f z :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hright v) (hleft v) hprod
      (fun z _ => (hq.differentiable (by simp)).differentiableAt)
      (fun z _ => (hf.1.differentiable (by simp)).differentiableAt)
  have pair_left (z : ℂ) :
      (weight z : ℂ) * dbar f z * conj (g z) =
        (2 : ℂ)⁻¹ * (q z * fderiv ℝ f z 1 + Complex.I * (q z * fderiv ℝ f z Complex.I)) := by
    simp only [q, p, map_mul, Complex.conj_ofReal, dbar, div_eq_mul_inv]
    ring
  have pair_right (z : ℂ) :
      (weight z : ℂ) * f z * conj (weightedAdjoint g z) =
        (2 : ℂ)⁻¹ * (-(fderiv ℝ q z 1 * f z) + Complex.I * (-(fderiv ℝ q z Complex.I * f z))) := by
    by_cases hz : z = 0
    · subst z
      rw [image_eq_zero_of_notMem_tsupport hf.2.2]
      simp
    have hw : (weight z : ℂ) ≠ 0 := by exact_mod_cast (weight_pos hz).ne'
    have hqv (v : ℂ) : fderiv ℝ q z v = conj (fderiv ℝ p z v) :=
      conj_derivative ((hp.differentiable (by simp)).differentiableAt) v
    simp only [weightedAdjoint, dz, hqv, map_div₀, map_neg,
      map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    field_simp
    ring
  simp_rw [pair_left, pair_right, integral_const_mul]
  have hneg (v : ℂ) : Integrable (fun z => -(fderiv ℝ q z v * f z)) := (hright v).neg
  rw [integral_add (hleft 1) ((hleft Complex.I).const_mul _),
    integral_add (hneg 1) ((hneg Complex.I).const_mul _)]
  simp only [integral_const_mul, integral_neg, ibp]

theorem result : type_of% @main :=
  ⟨fun _ hz => weight_pos hz, weight_smooth, adjoint_pairing, fun f _ hz => regular_laplace f hz, Complex.conjCLE.contDiff,
    fun _ hz => reciprocal hz, nonextend⟩

end OMA.S_mo_349591

theorem OMA.solution : type_of% @OMA.S_mo_349591.main := OMA.S_mo_349591.result
