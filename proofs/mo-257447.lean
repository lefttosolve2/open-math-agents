import OMAStatements.S_mo_257447

/-!
The finite weighted Laplace operator and its adjoint are operator-norm sums of
rank-one Taylor terms. Uniqueness of the power series and density of polynomial
functions give injectivity on both sides. The compact spectral theorem then gives
the singular bases. A vector in the first n+1 right singular directions that
annihilates the first n moments yields the stated factorial tail estimate.
-/

open MeasureTheory Set Filter Topology ContinuousLinearMap Module.End
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section
namespace OMA.WeightedLaplace

private abbrev I (a b : ℝ) := ↥(Icc a b)

private def μ (a b : ℝ) : Measure (I a b) :=
  (volume : Measure ℝ).comap Subtype.val

private abbrev H (a b : ℝ) := Lp ℝ 2 (μ a b)

private instance (a b : ℝ) : CompactSpace (I a b) := isCompact_iff_compactSpace.mp isCompact_Icc

private lemma μ_univ (a b : ℝ) : μ a b univ = ENNReal.ofReal (b - a) := by
  rw [μ, comap_subtype_coe_apply measurableSet_Icc, image_univ, Subtype.range_coe,
    Real.volume_Icc]

private instance (a b : ℝ) : IsFiniteMeasure (μ a b) := ⟨by
  rw [μ_univ]
  exact ENNReal.ofReal_lt_top⟩

private lemma μ_openPos {a b : ℝ} (hab : a < b) : (μ a b).IsOpenPosMeasure := by
  constructor
  intro U ho hn
  obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨x, hx⟩ := hn
  have hcl : (x : ℝ) ∈ closure (Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact x.property
  obtain ⟨y, hy⟩ := (mem_closure_iff_nhds'.1 hcl) V (hv.mem_nhds hx)
  have hsub : V ∩ Ioo a b ⊆ ((↑) : I a b → ℝ) '' (((↑) : I a b → ℝ) ⁻¹' V) := by
    rintro z ⟨hz, ha, hb⟩
    exact ⟨⟨z, ha.le, hb.le⟩, hz, rfl⟩
  rw [μ, comap_subtype_coe_apply measurableSet_Icc]
  exact ((hv.inter isOpen_Ioo).measure_pos volume ⟨y, hy, y.property⟩ |>.trans_le
    (measure_mono hsub)).ne'

private abbrev toH (a b : ℝ) : C(I a b, ℝ) →L[ℝ] H a b :=
  ContinuousMap.toLp 2 (μ a b) ℝ

private lemma toH_norm {a b : ℝ} (hab : a ≤ b) :
    ‖toH a b‖ ≤ Real.sqrt (b-a) := by
  refine (ContinuousMap.toLp_norm_le (μ a b)).trans_eq ?_
  change ((μ a b univ).toReal) ^ _ = _
  rw [μ_univ,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), Real.sqrt_eq_rpow]
  norm_num

private lemma dense_toH (a b : ℝ) : DenseRange (toH a b) := by
  change Dense ((toH a b).range.toAddSubgroup : Set (H a b))
  rw [ContinuousMap.range_toLp]
  exact Lp.boundedContinuousFunction_dense ℝ (μ a b) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)

private def coordinate (a b : ℝ) : C(I a b, ℝ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private lemma polynomial_dense_zero {a b : ℝ} {D : C(I a b, ℝ) →L[ℝ] ℝ}
    (h : ∀ n : ℕ, D ((coordinate a b)^n) = 0) : D = 0 := by
  have hp : ∀ p : Polynomial ℝ, D (Polynomial.toContinuousMapOnAlgHom (Icc a b) p) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | monomial n r =>
      have he : Polynomial.toContinuousMapOnAlgHom (Icc a b) (Polynomial.monomial n r) =
        r • (coordinate a b)^n := by
        ext x
        simp [coordinate]
      rw [he, map_smul, h, smul_zero]
  have hd : Dense (polynomialFunctions (Icc a b) : Set C(I a b, ℝ)) := by
    rw [dense_iff_closure_eq]
    change ((polynomialFunctions (Icc a b)).topologicalClosure : Set C(I a b, ℝ)) = univ
    rw [polynomialFunctions.topologicalClosure]
    rfl
  ext u
  refine congrFun (Continuous.ext_on hd D.continuous continuous_const ?_) u
  intro p hmem
  rw [polynomialFunctions_coe] at hmem
  obtain ⟨q, rfl⟩ := hmem
  exact hp q

private def rank {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : X) (y : Y) : X →L[ℝ] Y :=
  (innerSL ℝ x).smulRight y

private lemma rank_apply {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : X) (y : Y) (h : X) :
    rank x y h = (⟪x, h⟫ : ℝ) • y := rfl

private lemma norm_rank {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : X) (y : Y) :
    ‖rank x y‖ = ‖x‖ * ‖y‖ := by
  rw [rank, norm_smulRight_apply, innerSL_apply_norm]

private abbrev J (W : ℝ) := I (-W) W
private abbrev L (W : ℝ) := H (-W) W

private def monomial (W : ℝ) (n : ℕ) : C(J W, ℝ) := (coordinate (-W) W)^n
private def weight (W : ℝ) : C(J W, ℝ) :=
  ⟨fun x => (Real.cosh x)⁻¹, (Real.continuous_cosh.comp continuous_subtype_val).inv₀
    fun _ => (Real.cosh_pos _).ne'⟩
private def weighted (W : ℝ) (n : ℕ) : C(J W, ℝ) := weight W * monomial W n

@[simp] private lemma monomial_apply (W : ℝ) (n : ℕ) (x : J W) :
    monomial W n x = (x : ℝ)^n := rfl

@[simp] private lemma weighted_apply (W : ℝ) (n : ℕ) (x : J W) :
    weighted W n x = (Real.cosh x)⁻¹ * (x : ℝ)^n := rfl

private lemma norm_monomial {W : ℝ} (hW : 0 ≤ W) (n : ℕ) :
    ‖monomial W n‖ ≤ W^n := by
  refine (ContinuousMap.norm_le _ (pow_nonneg hW n)).2 fun x => ?_
  rw [monomial_apply, norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 x.property) _

private lemma norm_weighted {W : ℝ} (hW : 0 ≤ W) (n : ℕ) :
    ‖weighted W n‖ ≤ W^n := by
  refine (ContinuousMap.norm_le _ (pow_nonneg hW n)).2 fun x => ?_
  rw [weighted_apply, norm_mul, norm_inv, Real.norm_of_nonneg (Real.cosh_pos _).le,
    norm_pow, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (Real.one_le_cosh _))
    (pow_nonneg (abs_nonneg _) _)).trans
    (by simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 x.property) n)

private lemma norm_toH_J {W : ℝ} (hW : 0 ≤ W) :
    ‖toH (-W) W‖ ≤ Real.sqrt (2 * W) := by
  convert toH_norm (a := -W) (b := W) (by linarith) using 2
  ring


private abbrev X := L 1
private abbrev C₁ := C(J 1, ℝ)

private def coeff (n : ℕ) : ℝ := (-1 : ℝ)^n / n.factorial

private lemma coeff_ne_zero (n : ℕ) : coeff n ≠ 0 := by
  unfold coeff
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast n.factorial_ne_zero)

private lemma norm_coeff (n : ℕ) : ‖coeff n‖ = 1 / (n.factorial : ℝ) := by
  simp [coeff, norm_div, norm_pow]

private def TM (W : ℝ) (n : ℕ) : L W →L[ℝ] C₁ :=
  coeff n • rank (toH (-W) W (weighted W n)) (monomial 1 n)
private def AM (W : ℝ) (n : ℕ) : X →L[ℝ] C(J W, ℝ) :=
  coeff n • rank (toH (-1) 1 (monomial 1 n)) (weighted W n)

private lemma norm_TM {W : ℝ} (hW : 0 ≤ W) (n : ℕ) :
    ‖TM W n‖ ≤ Real.sqrt (2 * W) * (W^n / (n.factorial : ℝ)) := by
  unfold TM
  apply (ContinuousLinearMap.opNorm_smul_le _ _).trans
  rw [norm_rank, norm_coeff]
  have hw : ‖toH (-W) W (weighted W n)‖ ≤ Real.sqrt (2 * W) * W^n :=
    ((toH (-W) W).le_opNorm _).trans
      (mul_le_mul (norm_toH_J hW) (norm_weighted hW n) (norm_nonneg _) (by positivity))
  have hp : ‖monomial 1 n‖ ≤ 1 := by simpa using norm_monomial zero_le_one n
  calc
    _ ≤ (1 / (n.factorial : ℝ)) * ((Real.sqrt (2 * W) * W^n) * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hw hp (norm_nonneg _) (by positivity)) (by positivity)
    _ = _ := by ring

private lemma norm_AM {W : ℝ} (hW : 0 ≤ W) (n : ℕ) :
    ‖AM W n‖ ≤ Real.sqrt 2 * (W^n / (n.factorial : ℝ)) := by
  unfold AM
  apply (ContinuousLinearMap.opNorm_smul_le _ _).trans
  rw [norm_rank, norm_coeff]
  have hx : ‖toH (-1) 1 (monomial 1 n)‖ ≤ Real.sqrt 2 * 1 :=
    ((toH (-1) 1).le_opNorm _).trans
      (mul_le_mul (by simpa using norm_toH_J zero_le_one)
        (by simpa using norm_monomial zero_le_one n) (norm_nonneg _) (by positivity))
  calc
    _ ≤ (1 / (n.factorial : ℝ)) * ((Real.sqrt 2 * 1) * W^n) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hx (norm_weighted hW n) (norm_nonneg _) (by positivity)) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
private lemma summable_TM {W : ℝ} (hW : 0 ≤ W) : Summable (TM W) :=
  Summable.of_norm_bounded (f := TM W) (g := fun n => Real.sqrt (2 * W) * (W^n / (n.factorial : ℝ)))
    ((Real.summable_pow_div_factorial W).mul_left _) (norm_TM hW)
set_option maxHeartbeats 1000000 in
private lemma summable_AM {W : ℝ} (hW : 0 ≤ W) : Summable (AM W) :=
  Summable.of_norm_bounded (f := AM W) (g := fun n => Real.sqrt 2 * (W^n / (n.factorial : ℝ)))
    ((Real.summable_pow_div_factorial W).mul_left _) (norm_AM hW)

private def Tcont (W : ℝ) : L W →L[ℝ] C₁ := ∑' n, TM W n
private def Acont (W : ℝ) : X →L[ℝ] C(J W, ℝ) := ∑' n, AM W n

private def T (W : ℝ) : L W →L[ℝ] X := (toH (-1) 1).comp (Tcont W)
private def A (W : ℝ) : X →L[ℝ] L W := (toH (-W) W).comp (Acont W)

private def term (W : ℝ) (n : ℕ) : L W →L[ℝ] X :=
  coeff n • rank (toH (-W) W (weighted W n)) (toH (-1) 1 (monomial 1 n))

private lemma toH_TM (W : ℝ) (n : ℕ) :
    (toH (-1) 1).comp (TM W n) = term W n := by
  ext1 x
  simp [TM, term, rank_apply, smul_smul]

private lemma toH_AM_apply (W : ℝ) (n : ℕ) (x : X) :
    toH (-W) W (AM W n x) =
      (coeff n * ⟪toH (-1) 1 (monomial 1 n), x⟫) • toH (-W) W (weighted W n) := by
  simp [AM, rank_apply, smul_smul]

private lemma norm_term {W : ℝ} (hW : 0 ≤ W) (n : ℕ) :
    ‖term W n‖ ≤ 2 * Real.sqrt W * (W^n / (n.factorial : ℝ)) := by
  rw [← toH_TM]
  calc
    ‖(toH (-1) 1).comp (TM W n)‖ ≤ ‖toH (-1) 1‖ * ‖TM W n‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ Real.sqrt 2 * (Real.sqrt (2 * W) * (W^n / (n.factorial : ℝ))) :=
      mul_le_mul (by simpa using norm_toH_J zero_le_one) (norm_TM hW _) (ContinuousLinearMap.opNorm_nonneg (TM W n)) (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc, ← mul_assoc,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma hasSum_term {W : ℝ} (hW : 0 ≤ W) : HasSum (term W) (T W) := by
  have h := (compL ℝ (L W) C₁ X (toH (-1) 1)).hasSum (summable_TM hW).hasSum
  simpa only [Function.comp_apply, ContinuousLinearMap.compL_apply, T, Tcont, toH_TM] using h

private lemma adjoint_pair {W : ℝ} (hW : 0 ≤ W) (f : L W) (g : X) :
    ⟪T W f, g⟫ = ⟪f, A W g⟫ := by
  have ht := (innerSL ℝ g).hasSum ((ContinuousLinearMap.apply ℝ X f).hasSum (hasSum_term hW))
  have ha := ((innerSL ℝ f).comp (toH (-W) W)).hasSum
    ((ContinuousLinearMap.apply ℝ C(J W, ℝ) g).hasSum (summable_AM hW).hasSum)
  rw [real_inner_comm g]
  refine HasSum.unique ht ?_
  convert ha using 1
  · ext n
    simp [term, rank_apply, smul_smul, toH_AM_apply,
      real_inner_comm g, real_inner_comm f]
    ring
  · rfl


private lemma moments_total {a b : ℝ} (w : C(I a b, ℝ)) (hw : ∀ x, w x ≠ 0)
    (f : H a b) (h : ∀ n : ℕ, ⟪toH a b (w * (coordinate a b)^n), f⟫ = 0) :
    f = 0 := by
  let D := (innerSL ℝ f).comp (toH a b)
  let D' := D.comp (ContinuousLinearMap.mulLeftRight ℝ (C(I a b, ℝ)) w 1)
  have hD' : D' = 0 := polynomial_dense_zero (fun n => by
    simpa [D', D, ContinuousLinearMap.mulLeftRight_apply, real_inner_comm f] using h n)
  let wi : C(I a b, ℝ) := ⟨fun x => (w x)⁻¹, w.continuous.inv₀ hw⟩
  have hwi (u : C(I a b, ℝ)) : w * (wi * u) = u := by
    ext x
    change w x * ((w x)⁻¹ * u x) = u x
    simp [hw]
  have hD (u : C(I a b, ℝ)) : D u = 0 := by
    have hx := congrFun (congrArg (fun L : C(I a b, ℝ) →L[ℝ] ℝ => (L : C(I a b, ℝ) → ℝ)) hD') (wi * u)
    simpa [D', ContinuousLinearMap.mulLeftRight_apply, hwi] using hx
  have he : (innerSL ℝ f : H a b → ℝ) = fun _ => 0 := by
    refine Continuous.ext_on (dense_toH a b) (innerSL ℝ f).continuous continuous_const ?_
    rintro _ ⟨u, rfl⟩
    exact hD u
  have hf := congrFun he f
  change ⟪f, f⟫ = 0 at hf
  exact inner_self_eq_zero.mp hf

private lemma series_eq_zero {d : ℕ → ℝ} {r : ℝ≥0} (hr : 0 < r)
    (hs : Summable (fun n => ‖d n‖ * (r : ℝ)^n))
    (hz : ∀ x : ℝ, |x| ≤ r → (∑' n, d n * x^n) = 0) : d = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ d
  have hR : (r : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable (by
    simpa [p, FormalMultilinearSeries.ofScalars_norm] using hs)
  have hpos : 0 < p.radius := (by exact_mod_cast hr : (0 : ℝ≥0∞) < r).trans_le hR
  have he : p.sum =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by exact_mod_cast hr : (0 : ℝ) < r)] with x hx
    have hx' : |x| ≤ r := (by simpa [Metric.mem_ball, Real.dist_eq] using hx : |x| < r).le
    change FormalMultilinearSeries.ofScalarsSum d x = 0
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    exact hz x hx'
  have hp := (p.hasFPowerSeriesOnBall hpos).hasFPowerSeriesAt.eq_zero_of_eventually he
  exact (FormalMultilinearSeries.ofScalars_series_eq_zero ℝ).mp hp

private lemma eval_Tcont {W : ℝ} (hW : 0 ≤ W) (f : L W) (x : J 1) :
    Tcont W f x =
      ∑' n, (coeff n * ⟪toH (-W) W (weighted W n), f⟫) * (x : ℝ)^n := by
  have he := (ContinuousMap.evalCLM ℝ x).hasSum
    ((ContinuousLinearMap.apply ℝ C₁ f).hasSum (summable_TM hW).hasSum)
  simpa [Tcont, TM, rank_apply, Function.comp_def, smul_smul, smul_eq_mul]
    using he.tsum_eq.symm

private lemma eval_Acont {W : ℝ} (hW : 0 ≤ W) (f : X) (y : J W) :
    Acont W f y = (Real.cosh y)⁻¹ *
      ∑' n, (coeff n * ⟪toH (-1) 1 (monomial 1 n), f⟫) * (y : ℝ)^n := by
  have he := (ContinuousMap.evalCLM ℝ y).hasSum
    ((ContinuousLinearMap.apply ℝ C(J W, ℝ) f).hasSum (summable_AM hW).hasSum)
  rw [← tsum_mul_left]
  refine he.tsum_eq.symm.trans ?_
  apply tsum_congr
  intro n
  simp [AM, rank_apply, smul_smul, smul_eq_mul]
  ring

private lemma T_zero {W : ℝ} (hW : 0 < W) {f : L W} (hf : T W f = 0) : f = 0 := by
  have : (μ (-1) 1).IsOpenPosMeasure := μ_openPos (by norm_num)
  have hconst : Tcont W f = 0 := by
    apply ContinuousMap.toLp_injective (μ (-1) 1) (𝕜 := ℝ) (p := 2)
    change T W f = toH (-1) 1 0
    simpa using hf
  let d (n : ℕ) := coeff n * ⟪toH (-W) W (weighted W n), f⟫
  have hs : Summable (fun n => ‖d n‖ * ((1 : ℝ≥0) : ℝ)^n) := by
    refine Summable.of_norm_bounded (f := fun n => ‖d n‖ * ((1 : ℝ≥0) : ℝ)^n)
      (g := fun n => (Real.sqrt (2*W)*‖f‖) * (W^n / (n.factorial : ℝ)))
      ((Real.summable_pow_div_factorial W).mul_left _) ?_
    intro n
    simp only [NNReal.coe_one, one_pow, mul_one, norm_norm, d]
    rw [norm_mul, norm_coeff]
    have hi : ‖(⟪toH (-W) W (weighted W n), f⟫ : ℝ)‖ ≤
        (Real.sqrt (2*W) * W^n) * ‖f‖ := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
      exact ((toH (-W) W).le_opNorm _).trans
        (mul_le_mul (norm_toH_J hW.le) (norm_weighted hW.le n) (norm_nonneg _) (by positivity))
    calc
      _ ≤ (1 / (n.factorial : ℝ)) * ((Real.sqrt (2*W) * W^n) * ‖f‖) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ = _ := by ring
  have hd : d = 0 := series_eq_zero (by norm_num : (0 : ℝ≥0) < 1) hs fun x hx => by
    let xx : J 1 := ⟨x, abs_le.mp hx⟩
    simpa [d, xx, hconst] using (eval_Tcont hW.le f xx).symm
  apply moments_total (weight W) (fun y => inv_ne_zero (Real.cosh_pos y).ne')
  intro n
  exact (mul_eq_zero.mp (congrFun hd n)).resolve_left (coeff_ne_zero n)

private lemma A_zero {W : ℝ} (hW : 0 < W) {f : X} (hf : A W f = 0) : f = 0 := by
  have : (μ (-W) W).IsOpenPosMeasure := μ_openPos (by linarith)
  have hconst : Acont W f = 0 := by
    apply ContinuousMap.toLp_injective (μ (-W) W) (𝕜 := ℝ) (p := 2)
    change A W f = toH (-W) W 0
    simpa using hf
  let d (n : ℕ) := coeff n * ⟪toH (-1) 1 (monomial 1 n), f⟫
  let r : ℝ≥0 := ⟨W, hW.le⟩
  have hs : Summable (fun n => ‖d n‖ * (r : ℝ)^n) := by
    refine Summable.of_norm_bounded (f := fun n => ‖d n‖ * (r : ℝ)^n)
      (g := fun n => (Real.sqrt 2 * ‖f‖) * (W^n / (n.factorial : ℝ)))
      ((Real.summable_pow_div_factorial W).mul_left _) ?_
    intro n
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [d, norm_mul, norm_coeff]
    have hi : ‖(⟪toH (-1) 1 (monomial 1 n), f⟫ : ℝ)‖ ≤ Real.sqrt 2 * ‖f‖ := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
      refine ((toH (-1) 1).le_opNorm _).trans ?_
      simpa using mul_le_mul (norm_toH_J zero_le_one) (norm_monomial zero_le_one n)
        (norm_nonneg (monomial 1 n)) (Real.sqrt_nonneg (2 * 1))
    calc
      _ ≤ (1 / (n.factorial : ℝ) * (Real.sqrt 2 * ‖f‖)) * W^n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) (by positivity)
      _ = _ := by ring
  have hd : d = 0 := series_eq_zero (show 0 < r from hW) hs fun y hy => by
    let yy : J W := ⟨y, abs_le.mp hy⟩
    have he := eval_Acont hW.le f yy
    rw [hconst] at he
    change 0 = (Real.cosh y)⁻¹ * ∑' n, d n * y^n at he
    exact (mul_eq_zero.mp he.symm).resolve_left (inv_ne_zero (Real.cosh_pos y).ne')
  apply moments_total (1 : C(J 1, ℝ)) (by simp)
  intro n
  have hn := (mul_eq_zero.mp (congrFun hd n)).resolve_left (coeff_ne_zero n)
  simpa [monomial] using hn


private def exponential (r z : ℝ) : C(J r, ℝ) :=
  ⟨fun y => Real.exp (-(z * (y : ℝ))), by fun_prop⟩

private lemma exponential_hasSum {r : ℝ} (hr : 0 ≤ r) (z : ℝ) :
    HasSum (fun n => (coeff n * z^n) • monomial r n) (exponential r z) := by
  have hs : Summable (fun n => (coeff n * z^n) • monomial r n) := by
    refine Summable.of_norm_bounded (f := fun n => (coeff n * z^n) • monomial r n)
      (g := fun n => (|z| * r)^n / (n.factorial : ℝ))
      (Real.summable_pow_div_factorial _) ?_
    intro n
    rw [norm_smul, norm_mul, norm_coeff, norm_pow, Real.norm_eq_abs]
    calc
      _ ≤ 1 / (n.factorial : ℝ) * |z|^n * r^n :=
        mul_le_mul_of_nonneg_left (norm_monomial hr n) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  convert hs.hasSum using 1
  ext y
  have h := ((ContinuousMap.evalCLM ℝ y).hasSum hs.hasSum).tsum_eq
  refine Eq.trans ?_ h
  have hexp := (NormedSpace.expSeries_div_hasSum_exp (-(z * (y : ℝ)))).tsum_eq
  rw [← Real.exp_eq_exp_ℝ] at hexp
  change Real.exp (-(z * (y : ℝ))) = _
  rw [← hexp]
  apply tsum_congr
  intro n
  change (-(z * (y : ℝ))) ^ n / (n.factorial : ℝ) = (coeff n * z^n) * (y : ℝ)^n
  rw [show -(z * (y : ℝ)) = (-1) * z * (y : ℝ) by ring, mul_pow, mul_pow, coeff]
  ring

private lemma integral_Lp_cont {a b : ℝ} (f : H a b) (g : C(I a b, ℝ)) :
    ⟪toH a b g, f⟫ = ∫ y, g y * f y ∂μ a b := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (μ a b) (𝕜 := ℝ) (p := 2) g] with y hy
  rw [hy]
  simp [mul_comm]

private lemma inner_exponential {r : ℝ} (hr : 0 ≤ r) (z : ℝ) (w : C(J r, ℝ)) (f : L r) :
    ⟪toH (-r) r (w * exponential r z), f⟫ =
      ∑' n, (coeff n * ⟪toH (-r) r (w * monomial r n), f⟫) * z^n := by
  let D := (((innerSL ℝ f).comp (toH (-r) r))).comp
    (ContinuousLinearMap.mulLeftRight ℝ (C(J r, ℝ)) w 1)
  have h := (D.hasSum (exponential_hasSum hr z)).tsum_eq.symm
  have hD (g : C(J r, ℝ)) : D g = ⟪toH (-r) r (w * g), f⟫ := by
    simp [D, ContinuousLinearMap.mulLeftRight_apply, real_inner_comm f]
  rw [hD] at h
  refine h.trans (tsum_congr fun n => ?_)
  rw [map_smul, hD, smul_eq_mul]
  ring

private lemma T_integral {W : ℝ} (hW : 0 ≤ W) (f : L W) (x : J 1) :
    Tcont W f x = ∫ y, (Real.exp (-((x : ℝ) * (y : ℝ))) / Real.cosh y) * f y ∂μ (-W) W := by
  rw [eval_Tcont hW]
  simp only [weighted]
  rw [← inner_exponential hW x (weight W) f, integral_Lp_cont]
  apply integral_congr_ae
  filter_upwards [] with y
  change ((Real.cosh y)⁻¹ * Real.exp (-((x : ℝ) * (y : ℝ)))) * f y = _
  ring

private lemma A_integral {W : ℝ} (hW : 0 ≤ W) (f : X) (y : J W) :
    Acont W f y = ∫ x, (Real.exp (-((x : ℝ) * (y : ℝ))) / Real.cosh y) * f x ∂μ (-1) 1 := by
  rw [eval_Acont hW]
  have ho := inner_exponential (r := 1) zero_le_one y 1 f
  simp only [one_mul] at ho
  rw [← ho, integral_Lp_cont, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  change (Real.cosh y)⁻¹ * (Real.exp (-((y : ℝ) * (x : ℝ))) * f x) = _
  rw [mul_comm (y : ℝ) (x : ℝ)]
  ring

private lemma H_infinite {a b : ℝ} (hab : a < b) : ¬ FiniteDimensional ℝ (H a b) := by
  have : (μ a b).IsOpenPosMeasure := μ_openPos hab
  let F := Polynomial.toContinuousMapOnAlgHom (Icc a b)
  have hF : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).2
    intro p hp
    apply p.eq_zero_of_infinite_isRoot
    refine (Icc_infinite hab).mono fun x hx => ?_
    have he := congrArg (fun g : C(I a b, ℝ) => g ⟨x, hx⟩) hp
    simpa [F, Polynomial.IsRoot] using he
  let G := (toH a b).toLinearMap.comp F.toLinearMap
  have hG : Function.Injective G :=
    (ContinuousMap.toLp_injective (μ a b) (𝕜 := ℝ) (p := 2)).comp hF
  intro h
  let n := Module.finrank ℝ (H a b) + 1
  have hlin := ((Polynomial.basisMonomials ℝ).linearIndependent.map' G
    (LinearMap.ker_eq_bot.mpr hG)).comp ((↑) : Fin n → ℕ) Fin.val_injective
  have hc := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hc
  dsimp [n] at hc
  omega

private lemma compact_T {W : ℝ} (hW : 0 ≤ W) : IsCompactOperator (T W) := by
  apply isCompactOperator_of_tendsto (hasSum_term hW).tendsto_sum_nat
  filter_upwards [] with n
  let K := compactOperator (RingHom.id ℝ) (L W) X
  change (∑ k ∈ Finset.range n, term W k) ∈ K
  apply K.sum_mem
  intro k hk
  let l := innerSL ℝ (toH (-W) W (weighted W k))
  let m := (ContinuousLinearMap.id ℝ ℝ).smulRight (toH (-1) 1 (monomial 1 k))
  have hc := (isCompactOperator_of_locallyCompactSpace_dom l).clm_comp m
  change IsCompactOperator (term W k)
  exact hc.smul (coeff k)



-- Finitely many eigenvalues above each positive threshold permit greedy enumeration.
private lemma enumerate_descending {ι : Type*} [Infinite ι] (l : ι → ℝ)
    (lp : ∀ i, 0 < l i) (lf : ∀ ε > 0, {i | ε ≤ l i}.Finite) :
    ∃ e : ℕ ≃ ι, Antitone (l ∘ e) := by
  classical
  have best (s : Finset ι) : ∃ i ∉ s, ∀ j ∉ s, l j ≤ l i := by
    obtain ⟨i, hi⟩ := s.exists_notMem
    let D := {j | l i ≤ l j} \ (s : Set ι)
    have hD : D.Finite := (lf _ (lp i)).sdiff
    obtain ⟨k, hk, hmax⟩ := D.exists_max_image l hD ⟨i, by simp only [mem_ofPred_eq, le_refl], hi⟩
    refine ⟨k, hk.2, fun j hj => ?_⟩
    by_cases hji : l i ≤ l j
    · exact hmax j ⟨hji, hj⟩
    · exact (le_of_not_ge hji).trans hk.1
  choose pick hp using best
  let used : ℕ → Finset ι := Nat.rec ∅ (fun _ s => insert (pick s) s)
  let seq (n : ℕ) : ι := pick (used n)
  have hnew (n : ℕ) : seq n ∉ used n := (hp _).1
  have hsu (n : ℕ) : used (n+1) = insert (seq n) (used n) := rfl
  have hmon : Monotone used := monotone_nat_of_le_succ fun n => by
    rw [hsu]
    exact Finset.subset_insert _ _
  have hin (i j : ℕ) (hij : i < j) : seq i ∈ used j :=
    hmon (Nat.succ_le_of_lt hij) (by simp [hsu])
  have hinj : Function.Injective seq :=
    Function.Injective.of_lt_imp_ne fun i j hij eq => hnew j (eq ▸ hin i j hij)
  have hsurj : Function.Surjective seq := by
    intro i
    by_contra! hi
    have hnot (n : ℕ) : i ∉ used n := by
      induction n with
      | zero => simp [used]
      | succ n ih => simp [hsu, (hi n).symm, ih]
    let target := {j | l i ≤ l j}
    have hfinite : Finite target := (lf _ (lp i)).to_subtype
    let φ (n : ℕ) : target := ⟨seq n, (hp (used n)).2 i (hnot n)⟩
    have : Finite ℕ := Finite.of_injective φ (fun j k h => hinj (congrArg Subtype.val h))
    exact not_finite ℕ
  let e := Equiv.ofBijective seq ⟨hinj, hsurj⟩
  refine ⟨e, antitone_nat_of_succ_le fun n => ?_⟩
  exact (hp (used n)).2 (seq (n+1)) (fun hn => hnew (n+1) (hmon n.le_succ hn))

set_option maxHeartbeats 1000000 in
private lemma finite_large {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : E →L[ℝ] E) (hS : IsCompactOperator S) (e : ι → E) (l : ι → ℝ)
    (he : Orthonormal ℝ e) (hEig : ∀ i, S (e i) = l i • e i)
    {ε : ℝ} (hp : 0 < ε) : {i | ε ≤ l i}.Finite := by
  have htb : TotallyBounded (S '' Metric.closedBall 0 1) :=
    (hS.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  obtain ⟨B, hB, hcover⟩ := Metric.totallyBounded_iff.1 htb (ε / 2) (by positivity)
  let K := {i | ε ≤ l i}
  have hball (i : K) : ∃ z : B, dist (S (e i)) z < ε / 2 := by
    have hmem : S (e i) ∈ S '' Metric.closedBall 0 1 := by
      refine ⟨e i, ?_, rfl⟩
      simp [Metric.mem_closedBall, dist_zero_right, he.norm_eq_one]
    simpa only [Set.mem_iUnion, Metric.mem_ball, Subtype.exists] using hcover hmem
  choose c hc using hball
  have hi : Function.Injective c := by
    intro i j hcij
    by_contra hij
    have hij' : (i : ι) ≠ j := fun h => hij (Subtype.ext h)
    have hlt : dist (S (e i)) (S (e j)) < ε := by
      have h := hc j
      rw [← hcij] at h
      exact (dist_triangle_right (S (e i)) (S (e j)) (c i)).trans_lt (by
        linarith [hc i])
    have hi0 : 0 ≤ l i := hp.le.trans i.property
    have hj0 : 0 ≤ l j := hp.le.trans j.property
    have hnorm : dist (S (e i)) (S (e j)) ^ 2 = (l i)^2 + (l j)^2 := by
      rw [dist_eq_norm, hEig, hEig, norm_sub_sq_real]
      simp [norm_smul, Real.norm_of_nonneg hi0, Real.norm_of_nonneg hj0, he.norm_eq_one,
        real_inner_smul_left, real_inner_smul_right, he.inner_eq_zero hij']
    have hsq := pow_lt_pow_left₀ hlt dist_nonneg (by norm_num : (2 : ℕ) ≠ 0)
    rw [hnorm] at hsq
    have hi2 := pow_le_pow_left₀ hp.le i.property 2
    nlinarith
  have : Finite B := hB.to_subtype
  let : Finite K := Finite.of_injective c hi
  exact Set.toFinite K

private lemma ordered_eigenbasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (S : E →L[ℝ] E) (hS : IsCompactOperator S) (hsym : S.IsSymmetric)
    (hpos : ∀ x, 0 ≤ (⟪S x, x⟫ : ℝ)) (hinj : Function.Injective S)
    (hinf : ¬ FiniteDimensional ℝ E) :
    ∃ (e : ℕ → E) (l : ℕ → ℝ), Orthonormal ℝ e ∧ Antitone l ∧ (∀ i, 0 < l i) ∧
      (∀ i, S (e i) = l i • e i) ∧ (∀ x : E, (∀ i, ⟪e i,x⟫ = 0) → x = 0) := by
  classical
  let V (r : ℝ) := eigenspace S.toLinearMap r
  have h0 : V 0 = ⊥ := by
    change eigenspace S.toLinearMap 0 = ⊥
    rw [eigenspace_zero, LinearMap.ker_eq_bot]
    exact hinj
  have fd (r : ℝ) : FiniteDimensional ℝ (V r) := by
    by_cases h : r = 0
    · subst r
      rw [h0]
      infer_instance
    · exact ContinuousLinearMap.finite_dimensional_eigenspace hS r h
  let Idx := Σ r : ℝ, Fin (Module.finrank ℝ (V r))
  let v (i : Idx) : E := (stdOrthonormalBasis ℝ (V i.1) i.2 : V i.1)
  have hn (i : Idx) : ‖v i‖ = 1 :=
    (stdOrthonormalBasis ℝ (V i.1)).orthonormal.norm_eq_one i.2
  have hv : Orthonormal ℝ v := by
    refine ⟨hn, ?_⟩
    rintro ⟨r, i⟩ ⟨s, j⟩ hne
    by_cases hrs : r = s
    · subst s
      exact (stdOrthonormalBasis ℝ (V r)).orthonormal.inner_eq_zero
        (fun h => hne (congrArg (Sigma.mk r) h))
    · exact hsym.orthogonalFamily_eigenspaces hrs
        (stdOrthonormalBasis ℝ (V r) i) (stdOrthonormalBasis ℝ (V s) j)
  have he (i : Idx) : S (v i) = i.1 • v i :=
    mem_eigenspace_iff.1 (stdOrthonormalBasis ℝ (V i.1) i.2).property
  have hp (i : Idx) : 0 < i.1 := by
    have h := hpos (v i)
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at h
    refine lt_of_le_of_ne h (fun hi => ?_)
    have hzero : S (v i) = 0 := by simp [he, ← hi]
    have hz := hinj (hzero.trans (map_zero S).symm)
    simpa [hz] using hn i
  have hcomplete (x : E) (ho : ∀ i, ⟪v i, x⟫ = 0) : x = 0 := by
    have hk : (⨆ r, V r) ≤ (innerSL ℝ x).ker := by
      apply iSup_le
      intro r y hy
      let b := stdOrthonormalBasis ℝ (V r)
      change ⟪x, y⟫ = 0
      have hb (i) : ⟪x, (b i : E)⟫ = 0 := by
        rw [real_inner_comm]
        exact ho ⟨r, i⟩
      have hy' := congrArg (fun w : V r => (w : E)) (b.toBasis.sum_repr ⟨y, hy⟩)
      change ((∑ i, (b.toBasis.repr ⟨y, hy⟩ i) • b.toBasis i : V r) : E) = y at hy'
      rw [← hy']
      push_cast
      simp [OrthonormalBasis.coe_toBasis, inner_sum, real_inner_smul_right, hb]
    have hx : x ∈ (⨆ r, V r)ᗮ := (Submodule.mem_orthogonal _ _).2 fun y hy => by
      rw [real_inner_comm]
      exact hk hy
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hS hsym] at hx
    exact hx
  have : Infinite Idx := by
    by_contra! h
    have : Finite Idx := h
    let U := Submodule.span ℝ (Set.range v)
    have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    have hU : Uᗮ = ⊥ := by
      apply eq_bot_iff.2
      intro x hx
      exact hcomplete x (fun i => (Submodule.mem_orthogonal _ _).1 hx _
        (Submodule.subset_span (mem_range_self i)))
    have htop : U = ⊤ := by
      have : CompleteSpace U := FiniteDimensional.complete ℝ U
      exact Submodule.orthogonal_eq_bot_iff.mp hU
    have : FiniteDimensional ℝ (⊤ : Submodule ℝ E) := htop ▸ inferInstanceAs (FiniteDimensional ℝ U)
    exact hinf (FiniteDimensional.of_injective Submodule.topEquiv.symm.toLinearMap Submodule.topEquiv.symm.injective)
  obtain ⟨q, hq⟩ := enumerate_descending (fun i : Idx => i.1) hp
    (fun ε hε => finite_large S hS v _ hv he hε)
  exact ⟨v ∘ q, (fun i => (q i).1), hv.comp q q.injective, hq, (fun i => hp _),
    (fun i => he _), (fun x hx => hcomplete x (fun i => by simpa using hx (q.symm i)))⟩


private lemma factorial_tail {W : ℝ} (hW : 0 ≤ W) (n k : ℕ) :
    W^(k+n) / ((k+n).factorial : ℝ) ≤
      (W^n / (n.factorial : ℝ)) * (W^k / (k.factorial : ℝ)) := by
  have h := Nat.le_of_dvd (Nat.factorial_pos (k+n)) (Nat.factorial_mul_factorial_dvd_factorial_add k n)
  rw [div_mul_div_comm, ← pow_add, add_comm n k, mul_comm (n.factorial : ℝ)]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast h

private def approximation (W : ℝ) (n : ℕ) : L W →L[ℝ] X :=
  ∑ k ∈ Finset.range n, term W k

private def bound (W : ℝ) (n : ℕ) : ℝ :=
  2 * Real.sqrt W * Real.exp W * W^n / (n.factorial : ℝ)

private lemma norm_error {W : ℝ} (hW : 0 ≤ W) (n : ℕ) :
    ‖T W - approximation W n‖ ≤ bound W n := by
  let v (k : ℕ) := term W (k+n)
  let d (k : ℕ) := (2 * Real.sqrt W * (W^n / (n.factorial : ℝ))) *
    (W^k / (k.factorial : ℝ))
  have h := hasSum_term hW
  have hn := h.summable.sum_add_tsum_nat_add n
  rw [h.tsum_eq] at hn
  have he : T W - approximation W n = ∑' k, v k := by rw [← hn, approximation, add_sub_cancel_left]
  have hbd (k : ℕ) : ‖v k‖ ≤ d k :=
    (norm_term hW (k+n)).trans (by
      dsimp only [d]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (factorial_tail hW n k)
        (show (0 : ℝ) ≤ 2 * Real.sqrt W by positivity))
  have hd : Summable d := (Real.summable_pow_div_factorial W).mul_left _
  have hs : Summable (fun k => ‖v k‖) := hd.of_nonneg_of_le
    (fun k => ContinuousLinearMap.opNorm_nonneg (v k)) hbd
  have hexp := (NormedSpace.expSeries_div_hasSum_exp W).tsum_eq
  rw [← Real.exp_eq_exp_ℝ] at hexp
  calc
    _ = ‖∑' k, v k‖ := congrArg norm he
    _ ≤ ∑' k, ‖v k‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k, d k := hs.tsum_le_tsum hbd hd
    _ = bound W n := by
      rw [bound]
      simp only [d, tsum_mul_left, hexp]
      ring

private lemma finite_dimensional_kernel {W : ℝ} (v : ℕ → L W) (hv : Orthonormal ℝ v) (n : ℕ) :
    ∃ c : Fin (n+1) → ℝ,
      (∑ i : Fin (n+1), c i • v i) ≠ 0 ∧
      approximation W n (∑ i : Fin (n+1), c i • v i) = 0 := by
  let e : Fin (n+1) → L W := fun i => v i
  have he : Orthonormal ℝ e := hv.comp ((↑) : Fin (n+1) → ℕ) Fin.val_injective
  let F := Fintype.linearCombination ℝ e
  let M : L W →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi
    (fun k => (innerSL ℝ (toH (-W) W (weighted W k))).toLinearMap)
  have hnon : ¬ Function.Injective (M.comp F) := by
    intro h
    have hc := LinearMap.finrank_le_finrank_of_injective h
    simp only [Module.finrank_fin_fun] at hc
    omega
  have hker : (M.comp F).ker ≠ ⊥ := fun h => hnon (LinearMap.ker_eq_bot.mp h)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨c, ?_, ?_⟩
  · intro h
    apply hc0
    ext i
    rw [← he.inner_right_fintype c i]
    change ⟪e i, ∑ i : Fin (n+1), c i • v i⟫ = 0
    rw [h, inner_zero_right]
  · have hm : M (F c) = 0 := hc
    change approximation W n (F c) = 0
    simp only [approximation, sum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    let j : Fin n := ⟨k, Finset.mem_range.1 hk⟩
    have hz : ⟪toH (-W) W (weighted W k), F c⟫ = 0 := congrFun hm j
    simp [term, rank_apply, hz]

-- The first n moments vanish on a nonzero vector in the first n+1 eigendirections.
private lemma singular_value_bound {W : ℝ} (hW : 0 < W)
    (v : ℕ → L W) (hv : Orthonormal ℝ v)
    (l : ℕ → ℝ) (hl : Antitone l) (hpos : ∀ i, 0 < l i)
    (heig : ∀ i, A W (T W (v i)) = l i • v i) (n : ℕ) :
    Real.sqrt (l n) ≤ bound W n := by
  obtain ⟨c, hc, hz⟩ := finite_dimensional_kernel v hv n
  let z := ∑ i : Fin (n+1), c i • v i
  let e : Fin (n+1) → L W := fun i => v i
  have he : Orthonormal ℝ e := hv.comp ((↑) : Fin (n+1) → ℕ) Fin.val_injective
  have hi (i : Fin (n+1)) : ⟪v i, z⟫ = c i := he.inner_right_fintype c i
  have hSq : ‖z‖^2 = ∑ i : Fin (n+1), c i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪(∑ i : Fin (n+1), c i • v i), z⟫ = _
    simp [sum_inner, real_inner_smul_left, hi, pow_two]
  have hTSq : ‖T W z‖^2 = ∑ i : Fin (n+1), l i * (c i ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, adjoint_pair hW.le, real_inner_comm]
    change ⟪A W (T W (∑ i : Fin (n+1), c i • v i)), z⟫ = _
    simp [map_sum, map_smul, heig, sum_inner, real_inner_smul_left, hi]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hLower : Real.sqrt (l n) * ‖z‖ ≤ ‖T W z‖ := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (norm_nonneg (T W z)) ?_
    rw [mul_pow, Real.sq_sqrt (hpos n).le, hSq, hTSq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (hl (Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)
  have hUpper : ‖T W z‖ ≤ bound W n * ‖z‖ := by
    have heq : (T W - approximation W n) z = T W z := by
      simp only [sub_apply, show approximation W n z = 0 from hz, sub_zero]
    rw [← heq]
    exact ((T W - approximation W n).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (norm_error hW.le n) (norm_nonneg z))
  exact le_of_mul_le_mul_right (hLower.trans hUpper) (norm_pos_iff.mpr hc)

private def extend {a b : ℝ} (g : C(I a b, ℝ)) (x : ℝ) : ℝ :=
  if hx : x ∈ Icc a b then g ⟨x, hx⟩ else 0

@[simp] private lemma extend_apply {a b : ℝ} (g : C(I a b, ℝ)) (x : I a b) :
    extend g x = g x := by simp [extend, x.property]

private lemma integral_interval_subtype {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, f x) = ∫ x : I a b, f x ∂μ a b := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
    μ, integral_subtype_comap measurableSet_Icc]

private lemma orthonormal_representatives {a b : ℝ} (hab : a ≤ b)
    (g : ℕ → C(I a b, ℝ)) (e : ℕ → H a b) (he : Orthonormal ℝ e)
    (hc : ∀ f : H a b, (∀ i, ⟪e i, f⟫ = 0) → f = 0)
    (hg : ∀ i, toH a b (g i) = e i) :
    OMA.S_mo_257447.CompleteOrthonormal a b (fun i => extend (g i)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro n
    apply continuousOn_iff_continuous_domRestrict.2
    have heq : (Icc a b).domRestrict (extend (g n)) = g n := by
      ext x
      exact extend_apply (g n) x
    rw [heq]
    exact (g n).continuous
  · intro i j
    rw [integral_interval_subtype hab]
    simp only [extend_apply]
    rw [← orthonormal_iff_ite.mp he i j]
    rw [← hg i, ← hg j, integral_Lp_cont]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (μ a b) (𝕜 := ℝ) (p := 2) (g j)] with x hx
    rw [hx]
  · intro f hf hf0
    let fs : I a b → ℝ := fun x => f x
    have hfm : MemLp f 2 ((μ a b).map ((↑) : I a b → ℝ)) := by
      rw [μ, map_comap_subtype_coe measurableSet_Icc]
      exact hf
    have hfp : MemLp fs 2 (μ a b) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).memLp_map_measure_iff.mp hfm
    let F : H a b := hfp.toLp fs
    have hF : F = 0 := hc F fun i => by
      rw [← hg i, integral_Lp_cont]
      have hz := hf0 i
      rw [integral_interval_subtype hab] at hz
      refine (integral_congr_ae ?_).trans hz
      filter_upwards [hfp.coeFn_toLp] with x hx
      rw [show F x = fs x from hx, extend_apply]
      exact mul_comm _ _
    apply (ae_restrict_iff_subtype measurableSet_Icc).2
    have hzero : F =ᵐ[μ a b] fun _ => 0 := by
      rw [hF]
      exact Lp.coeFn_zero ℝ 2 (μ a b)
    exact hfp.coeFn_toLp.symm.trans hzero

private lemma replace_in_integral {a b : ℝ} (hab : a ≤ b) (g : C(I a b, ℝ))
    (f : H a b) (hf : toH a b g = f) (k : ℝ → ℝ) :
    (∫ x in a..b, k x * extend g x) = ∫ x : I a b, k x * f x ∂μ a b := by
  rw [integral_interval_subtype hab]
  apply integral_congr_ae
  have he := ContinuousMap.coeFn_toLp (μ a b) (𝕜 := ℝ) (p := 2) g
  rw [show g.toLp 2 (μ a b) ℝ = f from hf] at he
  filter_upwards [he] with x hx
  rw [extend_apply, hx]

private theorem singular_system (W : ℝ) (hW : 0 < W) :
    ∃ (u v : ℕ → ℝ → ℝ) (σ : ℕ → ℝ),
      OMA.S_mo_257447.CompleteOrthonormal (-1) 1 u ∧
      OMA.S_mo_257447.CompleteOrthonormal (-W) W v ∧ Antitone σ ∧
      (∀ n, 0 < σ n ∧ σ n ≤ bound W n) ∧
      (∀ n x, x ∈ Icc (-1 : ℝ) 1 →
        (∫ y in (-W)..W, (Real.exp (-(x*y)) / Real.cosh y) * v n y) = σ n * u n x) ∧
      (∀ n y, y ∈ Icc (-W) W →
        (∫ x in (-1 : ℝ)..1, (Real.exp (-(x*y)) / Real.cosh y) * u n x) = σ n * v n y) := by
  classical
  let S := (A W).comp (T W)
  have hS : IsCompactOperator S := (compact_T hW.le).clm_comp (A W)
  have hsym : S.IsSymmetric := by
    intro f g
    change ⟪A W (T W f), g⟫ = ⟪f, A W (T W g)⟫
    rw [real_inner_comm g, ← adjoint_pair hW.le g (T W f),
      real_inner_comm (T W f), adjoint_pair hW.le f (T W g)]
  have hpos (f : L W) : 0 ≤ (⟪S f,f⟫ : ℝ) := by
    change 0 ≤ (⟪A W (T W f), f⟫ : ℝ)
    rw [real_inner_comm f, ← adjoint_pair hW.le, real_inner_self_eq_norm_sq]
    positivity
  have hinj : Function.Injective S := by
    apply (injective_iff_map_eq_zero S).2
    intro f hf
    change A W (T W f) = 0 at hf
    exact T_zero hW (A_zero hW hf)
  obtain ⟨v, l, hv, hl, hp, heig, hvc⟩ :=
    ordered_eigenbasis S hS hsym hpos hinj (H_infinite (by linarith))
  let σ (n : ℕ) := Real.sqrt (l n)
  have hσ (n : ℕ) : 0 < σ n := Real.sqrt_pos.2 (hp n)
  let u (n : ℕ) := (σ n)⁻¹ • T W (v n)
  have hTu (n : ℕ) : T W (v n) = σ n • u n := by
    rw [show u n = (σ n)⁻¹ • T W (v n) from rfl, smul_smul,
      mul_inv_cancel₀ (hσ n).ne', one_smul]
  have hAv (n : ℕ) : A W (u n) = σ n • v n := by
    have he : A W (T W (v n)) = l n • v n := heig n
    change A W ((σ n)⁻¹ • T W (v n)) = _
    rw [map_smul, he, smul_smul, ← Real.sq_sqrt (hp n).le]
    change ((σ n)⁻¹ * (σ n)^2) • v n = _
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ (hσ n).ne', one_mul]
  have hu : Orthonormal ℝ u := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have h := adjoint_pair hW.le (v i) (u j)
    rw [hTu i, hAv j] at h
    simp only [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp hv] at h
    by_cases hij : i = j
    · subst j
      simp only [if_true, mul_one] at *
      exact mul_left_cancel₀ (hσ i).ne' (h.trans (mul_one _).symm)
    · simp only [hij, if_false, mul_zero] at h ⊢
      exact (mul_eq_zero.mp h).resolve_left (hσ i).ne'
  have huc (f : X) (hf : ∀ i, ⟪u i,f⟫ = 0) : f = 0 := by
    apply A_zero hW
    apply hvc
    intro i
    rw [← adjoint_pair hW.le, hTu, real_inner_smul_left, hf, mul_zero]
  let U (n : ℕ) := (σ n)⁻¹ • Tcont W (v n)
  let V (n : ℕ) := (σ n)⁻¹ • Acont W (u n)
  have hU (n : ℕ) : toH (-1) 1 (U n) = u n := map_smul _ _ _
  have hV (n : ℕ) : toH (-W) W (V n) = v n := by
    change toH (-W) W ((σ n)⁻¹ • Acont W (u n)) = _
    rw [map_smul, show toH (-W) W (Acont W (u n)) = A W (u n) from rfl, hAv,
      smul_smul, inv_mul_cancel₀ (hσ n).ne', one_smul]
  refine ⟨fun n => extend (U n), fun n => extend (V n), σ,
    orthonormal_representatives (by norm_num) U u hu huc hU,
    orthonormal_representatives (by linarith) V v hv hvc hV,
    fun i j hij => Real.sqrt_le_sqrt (hl hij), ?_, ?_, ?_⟩
  · exact fun n => ⟨hσ n, singular_value_bound hW v hv l hl hp heig n⟩
  · intro n x hx
    let t : J 1 := ⟨x, hx⟩
    rw [replace_in_integral (by linarith) (V n) (v n) (hV n), ← T_integral hW.le (v n) t]
    change _ = σ n * extend (U n) x
    rw [show extend (U n) x = U n t from extend_apply (U n) t]
    change Tcont W (v n) t = σ n * ((σ n)⁻¹ * Tcont W (v n) t)
    rw [← mul_assoc, mul_inv_cancel₀ (hσ n).ne', one_mul]
  · intro n y hy
    let t : J W := ⟨y, hy⟩
    rw [replace_in_integral (by norm_num) (U n) (u n) (hU n), ← A_integral hW.le (u n) t]
    change _ = σ n * extend (V n) y
    rw [show extend (V n) y = V n t from extend_apply (V n) t]
    change Acont W (u n) t = σ n * ((σ n)⁻¹ * Acont W (u n) t)
    rw [← mul_assoc, mul_inv_cancel₀ (hσ n).ne', one_mul]

end OMA.WeightedLaplace

theorem OMA.solution : type_of% @OMA.S_mo_257447.main :=
  OMA.WeightedLaplace.singular_system

