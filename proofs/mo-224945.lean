import OMAStatements.S_mo_224945

namespace OMA.P_mo_224945

open OMA.S_mo_224945 MeasureTheory Set Filter Function
open scoped Topology

private noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def cutoff (x : ℝ) : ℝ := bump (x / 3)

private noncomputable def coeff (x : ℝ) : ℝ := (1 + bump x) ^ 4

private noncomputable def test (x : ℝ) : ℝ := cutoff x / (1 + bump x)

private theorem bump_smooth : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (bump : ℝ → ℝ) :=
  bump.contDiff

private theorem cutoff_smooth : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) cutoff :=
  bump_smooth.comp (contDiff_id.div_const _)

private theorem coeff_smooth : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) coeff :=
  (contDiff_const.add bump_smooth).pow _

private theorem test_smooth : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) test :=
  cutoff_smooth.div (contDiff_const.add bump_smooth)
    (fun x => ne_of_gt (by linarith [bump.nonneg (x := x)]))

private theorem cutoff_one {x : ℝ} (hx : |x| ≤ 2) : cutoff x = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  change |x| / 3 ≤ 1
  linarith

private theorem cutoff_deriv (x : ℝ) : deriv cutoff x = deriv bump (x / 3) / 3 := by
  exact ((bump_smooth.differentiable (by simp) (x / 3)).hasDerivAt.comp x
    ((hasDerivAt_id x).div_const 3)).deriv.trans (by ring)

private theorem bump_zero {x : ℝ} (hx : 2 ≤ |x|) : bump x = 0 := by
  apply bump.zero_of_le_dist
  simpa [Real.dist_eq, bump] using hx

private theorem bump_deriv_zero {x : ℝ} (hx : 2 < |x|) : deriv bump x = 0 := by
  have he : (bump : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    exact bump_zero (le_of_lt (show 2 < |y| from hy))
  rw [he.deriv_eq, deriv_const]

private theorem cutoff_deriv_zero {x : ℝ} (hx : |x| ≤ 2) : deriv cutoff x = 0 := by
  have hx' : x / 3 ∈ Metric.ball 0 bump.rIn := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    change |x| / 3 < 1
    linarith
  have he := bump.eventuallyEq_one_of_mem_ball hx'
  rw [cutoff_deriv, he.deriv_eq]
  change deriv (fun _ : ℝ => (1 : ℝ)) _ / 3 = 0
  simp

private theorem cutoff_support : HasCompactSupport cutoff := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-6 : ℝ)) (b := 6)) fun x hx => ?_
  have h : 6 ≤ |x| := by
    rw [mem_Icc, not_and_or] at hx
    rcases hx with hx | hx
    · linarith [neg_le_abs x, lt_of_not_ge hx]
    · linarith [le_abs_self x, lt_of_not_ge hx]
  exact bump_zero (by rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]; linarith)

private theorem support_div {f g : ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => f x / g x) := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul_right

private theorem support_sq {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => f x ^ 2) := by
  simp_rw [pow_two]
  change HasCompactSupport (f * f)
  exact hf.mul_right

private theorem smooth_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (deriv f) :=
  ContDiff.deriv' (by simpa using hf)

private theorem test_support : HasCompactSupport test :=
  support_div cutoff_support

private theorem coeff_support : HasCompactSupport (fun x => coeff x - 1) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun x hx => ?_
  have h : 2 ≤ |x| := by
    rw [mem_Icc, not_and_or] at hx
    rcases hx with hx | hx
    · linarith [neg_le_abs x, lt_of_not_ge hx]
    · linarith [le_abs_self x, lt_of_not_ge hx]
  simp [coeff, bump_zero h]

private theorem point_energy (x : ℝ) :
    coeff x * deriv test x ^ 2 + deriv coeff x / 2 * test x * deriv test x =
      deriv cutoff x ^ 2 - deriv bump x ^ 2 := by
  have hb : DifferentiableAt ℝ (bump : ℝ → ℝ) x := bump_smooth.differentiable (by simp) x
  have hc : DifferentiableAt ℝ cutoff x := cutoff_smooth.differentiable (by simp) x
  have hp : 0 < 1 + bump x := by linarith [bump.nonneg (x := x)]
  have hsum : HasDerivAt (fun y => 1 + bump y) (deriv bump x) x := hb.hasDerivAt.const_add 1
  have hdtest : deriv test x =
      (deriv cutoff x * (1 + bump x) - cutoff x * deriv bump x) / (1 + bump x) ^ 2 :=
    (hc.hasDerivAt.div hsum hp.ne').deriv
  have hdcoeff : deriv coeff x = 4 * (1 + bump x) ^ 3 * deriv bump x := by
    have hd := (hsum.pow 4).deriv
    change deriv coeff x = _ at hd
    simpa using hd
  rw [hdtest, hdcoeff, coeff, test]
  by_cases hx : |x| ≤ 2
  · rw [cutoff_one hx, cutoff_deriv_zero hx]
    field_simp
    ring
  · have h := lt_of_not_ge hx
    simp [bump_zero h.le, bump_deriv_zero h]

private theorem bump_energy_pos : 0 < ∫ x, deriv bump x ^ 2 := by
  have hc : Continuous (fun x => deriv bump x ^ 2) :=
    (bump_smooth.continuous_deriv (by simp)).pow _
  have hi : Integrable (fun x => deriv bump x ^ 2) :=
    hc.integrable_of_hasCompactSupport (support_sq bump.hasCompactSupport.deriv)
  obtain ⟨x, _, hx⟩ := exists_deriv_eq_slope (bump : ℝ → ℝ) (by norm_num : (0 : ℝ) < 2)
    bump_smooth.continuous.continuousOn (bump_smooth.differentiable (by simp)).differentiableOn
  have hb0 : bump 0 = 1 := bump.one_of_mem_closedBall (by norm_num [bump])
  have hb2 : bump 2 = 0 := bump_zero (by norm_num)
  rw [hb0, hb2] at hx
  exact integral_pos_of_integrable_nonneg_nonzero hc hi (fun x => sq_nonneg _) (by rw [hx]; norm_num)

private theorem cutoff_energy :
    (∫ x, deriv cutoff x ^ 2) = (∫ x, deriv bump x ^ 2) / 3 := by
  simp_rw [cutoff_deriv, div_pow, integral_div]
  rw [Measure.integral_comp_div (fun x => deriv bump x ^ 2) 3]
  norm_num [smul_eq_mul]
  ring

private theorem ibp {f g : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f) (hg : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) g)
    (hfc : HasCompactSupport f) :
    (∫ x, f x * deriv g x) = - ∫ x, deriv f x * g x := by
  have h₁ : Integrable (fun x => deriv f x * g x) :=
    ((hf.continuous_deriv (by simp)).mul hg.continuous).integrable_of_hasCompactSupport
      hfc.deriv.mul_right
  have h₂ : Integrable (fun x => f x * deriv g x) :=
    (hf.continuous.mul (hg.continuous_deriv (by simp))).integrable_of_hasCompactSupport hfc.mul_right
  have h₃ : Integrable (fun x => f x * g x) :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfc.mul_right
  simpa only [fderiv_apply_one_eq_deriv] using
    (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := (1 : ℝ)) (μ := volume)
      (by simpa only [fderiv_apply_one_eq_deriv] using h₁)
      (by simpa only [fderiv_apply_one_eq_deriv] using h₂)
      h₃ (fun x _ => hf.differentiable (by simp) x)
      (fun x _ => hg.differentiable (by simp) x))

private theorem weyl_energy (h : ℝ) :
    (∫ x, test x * weylQuadratic h coeff test x) =
      h ^ 2 * ∫ x, coeff x * deriv test x ^ 2 + deriv coeff x / 2 * test x * deriv test x := by
  have htest' : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (deriv test) := smooth_deriv test_smooth
  have hcoeff' : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (deriv coeff) := smooth_deriv coeff_smooth
  let A (x : ℝ) := (test x * coeff x) * deriv (deriv test) x
  let B (x : ℝ) := (test x * deriv coeff x) * deriv test x
  let C (x : ℝ) := (test x ^ 2 / 4) * deriv (deriv coeff) x
  let D (x : ℝ) := coeff x * deriv test x ^ 2
  have hA : Integrable A :=
    ((test_smooth.continuous.mul coeff_smooth.continuous).mul
      (htest'.continuous_deriv (by simp))).integrable_of_hasCompactSupport
        test_support.mul_right.mul_right
  have hB : Integrable B :=
    ((test_smooth.continuous.mul hcoeff'.continuous).mul htest'.continuous).integrable_of_hasCompactSupport
      test_support.mul_right.mul_right
  have hC : Integrable C :=
    (((test_smooth.continuous.pow 2).div_const 4).mul
      (hcoeff'.continuous_deriv (by simp))).integrable_of_hasCompactSupport
        (support_div (g := fun _ => 4) (support_sq test_support)).mul_right
  have hD : Integrable D :=
    (coeff_smooth.continuous.mul (htest'.continuous.pow 2)).integrable_of_hasCompactSupport
      ((support_sq test_support.deriv).mul_left)
  have hA' : (∫ x, A x) = -((∫ x, D x) + ∫ x, B x) := by
    rw [← integral_add hD hB]
    have he : (fun x => deriv (fun y => test y * coeff y) x * deriv test x) = fun x => D x + B x := by
      funext x
      have h₁ := (test_smooth.differentiable (by simp) x).hasDerivAt
      have h₂ := (coeff_smooth.differentiable (by simp) x).hasDerivAt
      have hd : HasDerivAt (fun y => test y * coeff y)
          (deriv test x * coeff x + test x * deriv coeff x) x := h₁.mul h₂
      rw [hd.deriv]
      dsimp [D, B]
      ring
    simpa only [he] using
      (ibp (test_smooth.mul coeff_smooth) htest' test_support.mul_right)
  have hC' : (∫ x, C x) = -(∫ x, B x / 2) := by
    have he : (fun x => deriv (fun y => test y ^ 2 / 4) x * deriv coeff x) = fun x => B x / 2 := by
      funext x
      have hd := (test_smooth.differentiable (by simp) x).hasDerivAt
      have hp := ((hd.pow 2).div_const 4).deriv
      change deriv (fun y => test y ^ 2 / 4) x = _ at hp
      rw [hp]
      dsimp [B]
      ring
    simpa only [he] using
      (ibp ((test_smooth.pow 2).div_const 4) hcoeff' (support_div (g := fun _ => 4) (support_sq test_support)))
  have hl (x : ℝ) : test x * weylQuadratic h coeff test x = -(h ^ 2) * (A x + B x + C x) := by
    unfold weylQuadratic
    dsimp [A, B, C]
    ring
  have hr (x : ℝ) :
      coeff x * deriv test x ^ 2 + deriv coeff x / 2 * test x * deriv test x = D x + B x / 2 := by
    dsimp [D, B]
    ring
  simp_rw [hl, hr]
  rw [integral_const_mul]
  change -(h ^ 2) * (∫ x, (A + B) x + C x) = _
  have hB₂ : Integrable (fun x => B x / 2) := hB.div_const 2
  have hAB : (∫ x, (A + B) x) = (∫ x, A x) + ∫ x, B x := integral_add hA hB
  rw [integral_add (hA.add hB) hC, hAB, hA', hC', integral_add hD hB₂, integral_div]
  ring

private theorem coeff_ge (x : ℝ) : 1 ≤ coeff x := by
  change 1 ≤ (1 + bump x) ^ 4
  exact one_le_pow₀ (by linarith [bump.nonneg (x := x)])

private theorem coeff_deriv_bounded (k : ℕ) : BddAbove (range fun x => |iteratedDeriv k coeff x|) := by
  let B := Icc (-2 : ℝ) 2
  have hc : Continuous (fun x => |iteratedDeriv k coeff x|) :=
    (coeff_smooth.continuous_iteratedDeriv k (by exact_mod_cast (le_top : (k : ENat) ≤ ⊤))).abs
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hc.continuousOn :
    IsCompact ((fun x => |iteratedDeriv k coeff x|) '' B)).bddAbove
  refine ⟨max M 1, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ B
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · have hlocal : coeff =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
      have h : 2 ≤ |y| := by
        rw [mem_compl_iff, mem_Icc, not_and_or] at hy
        rcases hy with hy | hy
        · linarith [neg_le_abs y, lt_of_not_ge hy]
        · linarith [le_abs_self y, lt_of_not_ge hy]
      simp [coeff, bump_zero h]
    change |iteratedDeriv k coeff x| ≤ max M 1
    rw [hlocal.iteratedDeriv_eq k]
    rw [iteratedDeriv_const]
    split <;> simp

theorem solve : type_of% @OMA.S_mo_224945.main := by
  refine ⟨coeff, coeff_smooth, coeff_support, coeff_deriv_bounded, ?_, ?_, ?_⟩
  · intro x ξ
    have h := zero_lt_one.trans_le (coeff_ge x)
    exact ⟨mul_nonneg h.le (sq_nonneg _), by simp [symbol, h.ne']⟩
  · intro x ξ hξ
    have h : 1 ≤ ξ ^ 2 := by
      rw [← sq_abs ξ]
      nlinarith [mul_nonneg (sub_nonneg.mpr hξ) (abs_nonneg ξ)]
    exact (show (1 + ξ ^ 2) / 2 ≤ ξ ^ 2 by linarith).trans
      (by simpa [symbol] using mul_le_mul_of_nonneg_right (coeff_ge x) (sq_nonneg ξ))
  · intro h hh
    refine ⟨test, test_smooth, test_support, ?_⟩
    rw [weyl_energy]
    simp_rw [point_energy]
    have hdg : Integrable (fun x => deriv bump x ^ 2) :=
      ((bump_smooth.continuous_deriv (by simp)).pow 2).integrable_of_hasCompactSupport
        (support_sq bump.hasCompactSupport.deriv)
    have hdc : Integrable (fun x => deriv cutoff x ^ 2) :=
      ((cutoff_smooth.continuous_deriv (by simp)).pow 2).integrable_of_hasCompactSupport
        (support_sq cutoff_support.deriv)
    rw [integral_sub hdc hdg, cutoff_energy]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith [bump_energy_pos])


end OMA.P_mo_224945

theorem OMA.solution : type_of% @OMA.S_mo_224945.main := by
  exact OMA.P_mo_224945.solve
