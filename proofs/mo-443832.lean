import OMAStatements.S_mo_443832

open Set MeasureTheory
open scoped Interval

private theorem squareProdIntegrable (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) :
    Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  rw [Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem squareIntegral_mono (f g : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hle : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f x y ≤ g x y) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f x y) ≤
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g x y) := by
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [integral_integral (squareProdIntegrable f hf), integral_integral (squareProdIntegrable g hg)]
  apply integral_mono_ae (squareProdIntegrable f hf) (squareProdIntegrable g hg)
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
  exact hle _ (Ioc_subset_Icc_self hz.1) _ (Ioc_subset_Icc_self hz.2)

theorem integral_jac_divergence (J G H dxG dyH : ℝ → ℝ → ℝ)
    (hJ : ∀ x y, J x y = 1 + dxG x y + dyH x y)
    (hG : ∀ x y, HasDerivAt (fun x' => G x' y) (dxG x y) x)
    (hH : ∀ x y, HasDerivAt (H x) (dyH x y) y)
    (hGc : Continuous (Function.uncurry dxG)) (hHc : Continuous (Function.uncurry dyH))
    (hGB : ∀ y, G 1 y = G 0 y) (hHB : ∀ x, H x 1 = H x 0) :
    (∫ x in 0..1, (∫ y in 0..1, J x y)) = 1 := by
  let s := Ioc (0 : ℝ) 1
  let μ := (volume : Measure ℝ).restrict s
  have h1 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) (μ.prod μ) :=
    squareProdIntegrable (fun _ _ => 1) continuous_const
  have hGi : Integrable (Function.uncurry dxG) (μ.prod μ) := squareProdIntegrable dxG hGc
  have hHi : Integrable (Function.uncurry dyH) (μ.prod μ) := squareProdIntegrable dyH hHc
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  change (∫ x, ∫ y, J x y ∂μ ∂μ) = 1
  simp_rw [hJ]
  have hsum := integral_integral_add (h1.add hGi) hHi
  have hsum₁ := integral_integral_add h1 hGi
  simp only [Pi.add_apply, Function.uncurry] at hsum hsum₁
  rw [hsum, hsum₁, integral_integral_swap hGi]
  have hGzero (y : ℝ) : (∫ x, dxG x y ∂μ) = 0 := by
    change (∫ x in Ioc (0 : ℝ) 1, dxG x y) = 0
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcontinuous : Continuous (fun x => dxG x y) :=
      hGc.comp (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hG x y)
      (hcontinuous.intervalIntegrable _ _), hGB, sub_self]
  have hHzero (x : ℝ) : (∫ y, dyH x y ∂μ) = 0 := by
    change (∫ y in Ioc (0 : ℝ) 1, dyH x y) = 0
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcontinuous : Continuous (dyH x) :=
      hHc.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hH x y)
      (hcontinuous.intervalIntegrable _ _), hHB, sub_self]
  simp only [hGzero, hHzero, integral_zero, add_zero]
  change (∫ x in Ioc (0 : ℝ) 1, ∫ y in Ioc (0 : ℝ) 1, (1 : ℝ)) = 1
  simp [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

namespace OMA.Mo443832Jacobian

open OMA.S_mo_443832

theorem projectedJacobian_integral (V : CylinderVariation) (t : ℝ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, projectedJacobian V t x y) = 1 := by
  let X := V.X t
  let Y := V.Y t
  let u : PlaneFunction := fun x y => X.value x y - x
  let G : PlaneFunction := fun x y => u x y * Y.dy x y
  let H : PlaneFunction := fun x y => Y.value x y - y - u x y * Y.dx x y
  let Gx : PlaneFunction := fun x y => (X.dx x y - 1) * Y.dy x y + u x y * V.mixedY t x y
  let Hy : PlaneFunction := fun x y => Y.dy x y - 1
    - (X.dy x y * Y.dx x y + u x y * V.mixedY t x y)
  have hu : Continuous (Function.uncurry u) := X.continuous_value.sub continuous_fst
  refine integral_jac_divergence (projectedJacobian V t) G H Gx Hy
    (fun x y => ?_) (fun x y => ?_) (fun x y => ?_) ?_ ?_ (fun y => ?_) (fun x => ?_)
  · dsimp [projectedJacobian, Gx, Hy, X, Y]
    ring
  · exact ((X.hasDerivAt_x x y).sub (hasDerivAt_id x)).mul (V.hasDerivAt_Yy_x t x y)
  · have hxu : HasDerivAt (u x) (X.dy x y) y := by
      change HasDerivAt (X.value x - fun _ : ℝ => x) (X.dy x y) y
      simpa only [sub_zero] using (X.hasDerivAt_y x y).sub (hasDerivAt_const y x)
    exact ((Y.hasDerivAt_y x y).sub (hasDerivAt_id y)).sub
      (hxu.mul (V.hasDerivAt_Yx_y t x y))
  · exact ((X.continuous_dx.sub continuous_const).mul Y.continuous_dy).add
      (hu.mul (V.mixedY_continuous t))
  · exact (Y.continuous_dy.sub continuous_const).sub
      ((X.continuous_dy.mul Y.continuous_dx).add (hu.mul (V.mixedY_continuous t)))
  · simp [G, u, X, V.leftBoundary, V.rightBoundary]
  · simp [H, u, X, Y, V.periodicX, V.periodicY, V.periodicYx]

theorem cylinderArea_initial (V : CylinderVariation) : cylinderArea V 0 = 1 := by
  have hxx (x y : ℝ) : (V.X 0).dx x y = 1 := by
    have h := (V.X 0).hasDerivAt_x x y
    simp only [V.initialX] at h
    exact h.unique (hasDerivAt_id x)
  have hxy (x y : ℝ) : (V.X 0).dy x y = 0 := by
    have h := (V.X 0).hasDerivAt_y x y
    change HasDerivAt (fun v => (V.X 0).value x v) ((V.X 0).dy x y) y at h
    simp only [V.initialX] at h
    exact h.unique (hasDerivAt_const y x)
  have hyx (x y : ℝ) : (V.Y 0).dx x y = 0 := by
    have h := (V.Y 0).hasDerivAt_x x y
    simp only [V.initialY] at h
    exact h.unique (hasDerivAt_const x y)
  have hyy (x y : ℝ) : (V.Y 0).dy x y = 1 := by
    have h := (V.Y 0).hasDerivAt_y x y
    change HasDerivAt (fun v => (V.Y 0).value x v) ((V.Y 0).dy x y) y at h
    simp only [V.initialY] at h
    exact h.unique (hasDerivAt_id y)
  have hrx (x y : ℝ) : (V.normal 0).dx x y = 0 := by
    have h := (V.normal 0).hasDerivAt_x x y
    simp only [V.initialNormal] at h
    exact h.unique (hasDerivAt_const x 0)
  have hry (x y : ℝ) : (V.normal 0).dy x y = 0 := by
    have h := (V.normal 0).hasDerivAt_y x y
    change HasDerivAt (fun v => (V.normal 0).value x v) ((V.normal 0).dy x y) y at h
    simp only [V.initialNormal] at h
    exact h.unique (hasDerivAt_const y 0)
  simp [cylinderArea, gramDeterminant, projectedJacobian, V.initialNormal, hxx, hxy, hyx, hyy,
    hrx, hry]

end OMA.Mo443832Jacobian

theorem squareIntegral_lt (f g : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hlt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f x y < g x y) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f x y) <
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g x y) := by
  let s := Ioc (0 : ℝ) 1
  let μ := (volume : Measure ℝ).restrict s
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [integral_integral (squareProdIntegrable f hf), integral_integral (squareProdIntegrable g hg)]
  change (∫ z, f z.1 z.2 ∂μ.prod μ) < ∫ z, g z.1 z.2 ∂μ.prod μ
  have hFG : (s ×ˢ s) ⊆ Function.support (fun z : ℝ × ℝ => g z.1 z.2 - f z.1 z.2) := by
    intro z hz
    exact (sub_pos.mpr (hlt _ (Ioc_subset_Icc_self hz.1) _ (Ioc_subset_Icc_self hz.2))).ne'
  have hPos : 0 < (μ.prod μ) (s ×ˢ s) := by
    rw [Measure.prod_prod]
    simp [μ, s, Real.volume_Ioc]
  have hNonnegative : ∀ᵐ z ∂μ.prod μ, 0 ≤ g z.1 z.2 - f z.1 z.2 := by
    rw [show μ.prod μ = ((volume : Measure ℝ).prod volume).restrict (s ×ˢ s) from
      Measure.prod_restrict s s]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
    exact (sub_pos.mpr (hlt _ (Ioc_subset_Icc_self hz.1) _ (Ioc_subset_Icc_self hz.2))).le
  have hfi : Integrable (fun z : ℝ × ℝ => f z.1 z.2) (μ.prod μ) := squareProdIntegrable f hf
  have hgi : Integrable (fun z : ℝ × ℝ => g z.1 z.2) (μ.prod μ) := squareProdIntegrable g hg
  have hI := (integral_pos_iff_support_of_nonneg_ae hNonnegative (hgi.sub hfi)).2
    (hPos.trans_le (measure_mono hFG))
  exact sub_pos.mp (by simpa only [Pi.sub_apply, integral_sub hgi hfi] using hI)

open Filter MeasureTheory
open scoped ContDiff Interval Topology

namespace OMA.Mo443832Proof

open OMA.S_mo_443832

noncomputable section

private def xCoordinate : DifferentiableCoordinates where
  value x _ := x
  dx _ _ := 1
  dy _ _ := 0
  continuous_value := continuous_fst
  continuous_dx := continuous_const
  continuous_dy := continuous_const
  hasDerivAt_x x _ := hasDerivAt_id x
  hasDerivAt_y x y := hasDerivAt_const y x

private def yCoordinate : DifferentiableCoordinates where
  value _ y := y
  dx _ _ := 0
  dy _ _ := 1
  continuous_value := continuous_snd
  continuous_dx := continuous_const
  continuous_dy := continuous_const
  hasDerivAt_x x y := hasDerivAt_const x y
  hasDerivAt_y _ y := hasDerivAt_id y

private def exponential (s : ℝ) : DifferentiableCoordinates where
  value x _ := Real.exp (s * x)
  dx x _ := s * Real.exp (s * x)
  dy _ _ := 0
  continuous_value := (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
  continuous_dx := continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
  continuous_dy := continuous_const
  hasDerivAt_x x _ := by
    simpa [mul_comm] using ((hasDerivAt_id x).const_mul s).exp
  hasDerivAt_y x y := hasDerivAt_const y (Real.exp (s * x))

private def scale (t : ℝ) (f : DifferentiableCoordinates) : DifferentiableCoordinates where
  value x y := t * f.value x y
  dx x y := t * f.dx x y
  dy x y := t * f.dy x y
  continuous_value := continuous_const.mul f.continuous_value
  continuous_dx := continuous_const.mul f.continuous_dx
  continuous_dy := continuous_const.mul f.continuous_dy
  hasDerivAt_x x y := (f.hasDerivAt_x x y).const_mul t
  hasDerivAt_y x y := (f.hasDerivAt_y x y).const_mul t

private def exponentialGraph (s : ℝ) : CylinderVariation where
  X _ := xCoordinate
  Y _ := yCoordinate
  normal t := scale t (exponential s)
  mixedY _ _ _ := 0
  mixedY_continuous _ := continuous_const
  hasDerivAt_Yy_x _ x _ := hasDerivAt_const x (1 : ℝ)
  hasDerivAt_Yx_y _ _ y := hasDerivAt_const y (0 : ℝ)
  leftBoundary _ _ := rfl
  rightBoundary _ _ := rfl
  periodicX _ _ := rfl
  periodicY _ _ := by simp [yCoordinate]
  periodicYx _ _ := rfl
  periodicNormal _ _ := rfl
  initialX _ _ := rfl
  initialY _ _ := rfl
  initialNormal _ _ := by simp [scale]
  smallNormal := by
    have hpos : 0 < 1 / (2 * Real.exp |s|) := by positivity
    have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ Metric.ball 0 (1 / (2 * Real.exp |s|)) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hpos)
    filter_upwards [hnear] with t ht x hx y _
    have habs : |t| < 1 / (2 * Real.exp |s|) := by
      simpa [Real.dist_eq] using ht
    have hbound : s * x ≤ |s| := calc
      s * x ≤ |s| * x := mul_le_mul_of_nonneg_right (le_abs_self s) hx.1
      _ ≤ |s| := by simpa using mul_le_mul_of_nonneg_left hx.2 (abs_nonneg s)
    change |t * Real.exp (s * x)| < 1 / 2
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbound) (abs_nonneg _))
    apply (lt_div_iff₀ (show 0 < 2 * Real.exp |s| by positivity)).mp at habs
    nlinarith
  Xx_limit := by
    have h : onSquareX xCoordinate = 1 := by ext z; rfl
    simpa only [h] using (tendsto_const_nhds :
      Tendsto (fun _ : ℝ ↦ onSquareX xCoordinate) (𝓝[≠] 0) (𝓝 (onSquareX xCoordinate)))
  Xy_limit := by
    have h : onSquareY xCoordinate = 0 := by ext z; rfl
    simpa only [h] using (tendsto_const_nhds :
      Tendsto (fun _ : ℝ ↦ onSquareY xCoordinate) (𝓝[≠] 0) (𝓝 (onSquareY xCoordinate)))
  Yx_limit := by
    have h : onSquareX yCoordinate = 0 := by ext z; rfl
    simpa only [h] using (tendsto_const_nhds :
      Tendsto (fun _ : ℝ ↦ onSquareX yCoordinate) (𝓝[≠] 0) (𝓝 (onSquareX yCoordinate)))
  Yy_limit := by
    have h : onSquareY yCoordinate = 1 := by ext z; rfl
    simpa only [h] using (tendsto_const_nhds :
      Tendsto (fun _ : ℝ ↦ onSquareY yCoordinate) (𝓝[≠] 0) (𝓝 (onSquareY yCoordinate)))

private theorem exponentialGraph_smooth (s : ℝ) : IsSmoothGraph (exponentialGraph s) := by
  refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, ?_⟩
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ p.1 * Real.exp (s * p.2.1))
  fun_prop

private theorem exponentialGraph_speed (s : ℝ) :
    HasNormalVelocity (exponentialGraph s) (exponential s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    ext z
    change Real.exp (s * (z.1 : ℝ)) = t⁻¹ * (t * Real.exp (s * (z.1 : ℝ)))
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    ext z
    change s * Real.exp (s * (z.1 : ℝ)) = t⁻¹ * (t * (s * Real.exp (s * (z.1 : ℝ))))
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  · apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun t ↦ by ext z; change 0 = t⁻¹ * (t * 0); ring
  · simp only [exponentialGraph, sub_self, smul_zero]
    exact tendsto_const_nhds
  · simp only [exponentialGraph, sub_self, smul_zero]
    exact tendsto_const_nhds

private theorem exponentialGraph_area (s : ℝ) (hs : s ^ 2 = 1) (t : ℝ) :
    cylinderArea (exponentialGraph s) t = 1 := by
  have hg (x y : ℝ) : gramDeterminant (exponentialGraph s) t x y = 1 := by
    simp [gramDeterminant, projectedJacobian, exponentialGraph, exponential,
      xCoordinate, yCoordinate, scale]
    ring_nf
    rw [show s ^ 2 = 1 from hs]
    ring
  simp [cylinderArea, hg]

end

end OMA.Mo443832Proof

open Filter MeasureTheory
open scoped ContDiff Interval Topology

namespace OMA.Mo443832Proof

open OMA.S_mo_443832

noncomputable section

private def jacobianOnSquare (V : CylinderVariation) (t : ℝ) : C(Square, ℝ) :=
  onSquareX (V.X t) * onSquareY (V.Y t) - onSquareY (V.X t) * onSquareX (V.Y t)

private def normalizedNormal (V : CylinderVariation) (t : ℝ) : C(Square, ℝ) :=
  t⁻¹ • onSquareValue (V.normal t)

private def normalizedNormalX (V : CylinderVariation) (t : ℝ) : C(Square, ℝ) :=
  t⁻¹ • onSquareX (V.normal t)

private def normalizedNormalY (V : CylinderVariation) (t : ℝ) : C(Square, ℝ) :=
  t⁻¹ • onSquareY (V.normal t)

private def firstMinor (V : CylinderVariation) (t : ℝ) : C(Square, ℝ) :=
  onSquareX (V.X t) * normalizedNormalY V t - onSquareY (V.X t) * normalizedNormalX V t

private def secondMinor (V : CylinderVariation) (t : ℝ) : C(Square, ℝ) :=
  onSquareX (V.Y t) * normalizedNormalY V t - onSquareY (V.Y t) * normalizedNormalX V t

private def normalizedDefect (V : CylinderVariation) (t : ℝ) : C(Square, ℝ) :=
  -normalizedNormal V t ^ 2 * jacobianOnSquare V t ^ 2 +
    (1 - (t • normalizedNormal V t) ^ 2) * firstMinor V t ^ 2 + secondMinor V t ^ 2

private theorem jacobianOnSquare_limit (V : CylinderVariation) :
    Tendsto (jacobianOnSquare V) (𝓝[≠] 0) (𝓝 1) := by
  change Tendsto (fun t ↦ onSquareX (V.X t) * onSquareY (V.Y t) -
    onSquareY (V.X t) * onSquareX (V.Y t)) _ _
  simpa using (V.Xx_limit.mul V.Yy_limit).sub (V.Xy_limit.mul V.Yx_limit)

private theorem normalizedDefect_limit (V : CylinderVariation)
    (h : HasNormalVelocity V (coordinateSum (exponential 1) (exponential (-1)))) :
    Tendsto (normalizedDefect V) (𝓝[≠] 0) (𝓝 (-4)) := by
  let f := coordinateSum (exponential 1) (exponential (-1))
  obtain ⟨hr, hrx, hry, _, _⟩ := h
  change Tendsto (normalizedNormal V) (𝓝[≠] 0) (𝓝 (onSquareValue f)) at hr
  change Tendsto (normalizedNormalX V) (𝓝[≠] 0) (𝓝 (onSquareX f)) at hrx
  have hz : onSquareY f = 0 := by
    ext z
    simp [f, onSquareY, onSquare, coordinateSum, exponential]
  change Tendsto (normalizedNormalY V) (𝓝[≠] 0) (𝓝 (onSquareY f)) at hry
  rw [hz] at hry
  have hfirst : Tendsto (firstMinor V) (𝓝[≠] 0) (𝓝 0) := by
    change Tendsto (fun t ↦ onSquareX (V.X t) * normalizedNormalY V t -
      onSquareY (V.X t) * normalizedNormalX V t) _ _
    simpa using (V.Xx_limit.mul hry).sub (V.Xy_limit.mul hrx)
  have hsecond : Tendsto (secondMinor V) (𝓝[≠] 0) (𝓝 (-onSquareX f)) := by
    change Tendsto (fun t ↦ onSquareX (V.Y t) * normalizedNormalY V t -
      onSquareY (V.Y t) * normalizedNormalX V t) _ _
    simpa using (V.Yx_limit.mul hry).sub (V.Yy_limit.mul hrx)
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun t ↦ t • normalizedNormal V t) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ht.smul hr
  have hc : Tendsto (fun t ↦ (1 : C(Square, ℝ)) - (t • normalizedNormal V t) ^ 2)
      (𝓝[≠] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hzero.pow 2)
  have hcombine := (((hr.pow 2).neg.mul ((jacobianOnSquare_limit V).pow 2)).add
    (hc.mul (hfirst.pow 2))).add (hsecond.pow 2)
  have hvalue : -(onSquareValue f) ^ 2 * (1 : C(Square, ℝ)) ^ 2
      + (1 : C(Square, ℝ)) * (0 : C(Square, ℝ)) ^ 2 + (-onSquareX f) ^ 2 = -4 := by
    ext z
    simp [f, onSquare, onSquareValue, onSquareX, coordinateSum, exponential]
    have he : Real.exp (z.1 : ℝ) * Real.exp (-(z.1 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    change -(Real.exp (z.1 : ℝ) + Real.exp (-(z.1 : ℝ))) ^ 2 +
      (Real.exp (z.1 : ℝ) + -Real.exp (-(z.1 : ℝ))) ^ 2 = -4
    nlinarith only [he]
  rw [hvalue] at hcombine
  exact hcombine

private theorem normalizedDefect_identity (V : CylinderVariation) {t : ℝ} (ht : t ≠ 0)
    (z : Square) :
    t ^ 2 * normalizedDefect V t z =
      gramDeterminant V t z.1 z.2 - projectedJacobian V t z.1 z.2 ^ 2 := by
  let x : ℝ := z.1
  let y : ℝ := z.2
  let r := (V.normal t).value x y
  let rx := (V.normal t).dx x y
  let ry := (V.normal t).dy x y
  let xx := (V.X t).dx x y
  let xy := (V.X t).dy x y
  let yx := (V.Y t).dx x y
  let yy := (V.Y t).dy x y
  let j := xx * yy - xy * yx
  change t ^ 2 * (-(t⁻¹ * r) ^ 2 * j ^ 2 +
    (1 - (t * (t⁻¹ * r)) ^ 2) * (xx * (t⁻¹ * ry) - xy * (t⁻¹ * rx)) ^ 2 +
    (yx * (t⁻¹ * ry) - yy * (t⁻¹ * rx)) ^ 2) =
      (1 - r ^ 2) * (j ^ 2 + (xx * ry - xy * rx) ^ 2) + (yx * ry - yy * rx) ^ 2 - j ^ 2
  field_simp [ht]
  <;> ring

private theorem continuous_jacobian (V : CylinderVariation) (t : ℝ) :
    Continuous (Function.uncurry (projectedJacobian V t)) :=
  ((V.X t).continuous_dx.mul (V.Y t).continuous_dy).sub
    ((V.X t).continuous_dy.mul (V.Y t).continuous_dx)

private theorem continuous_gram (V : CylinderVariation) (t : ℝ) :
    Continuous (Function.uncurry (gramDeterminant V t)) := by
  let X := V.X t
  let Y := V.Y t
  let r := V.normal t
  exact ((continuous_const.sub (r.continuous_value.pow 2)).mul
    (((continuous_jacobian V t).pow 2).add
      (((X.continuous_dx.mul r.continuous_dy).sub
        (X.continuous_dy.mul r.continuous_dx)).pow 2))).add
    (((Y.continuous_dx.mul r.continuous_dy).sub
      (Y.continuous_dy.mul r.continuous_dx)).pow 2)

private theorem gram_nonneg (V : CylinderVariation) (t x y : ℝ)
    (hr : |(V.normal t).value x y| < 1 / 2) : 0 ≤ gramDeterminant V t x y := by
  have hl : 0 ≤ 1 - (V.normal t).value x y ^ 2 := by
    rw [abs_lt] at hr
    nlinarith [mul_nonneg (show 0 ≤ 1 - (V.normal t).value x y by linarith)
      (show 0 ≤ 1 + (V.normal t).value x y by linarith)]
  unfold gramDeterminant
  positivity

private theorem sum_cannot_preserve_area (V : CylinderVariation)
    (h : HasNormalVelocity V (coordinateSum (exponential 1) (exponential (-1))))
    (ha : ∀ᶠ t in 𝓝 (0 : ℝ), cylinderArea V t = cylinderArea V 0) : False := by
  have hj := (Metric.tendsto_nhds.mp (jacobianOnSquare_limit V)) (1 / 2) (by norm_num)
  have hd := (Metric.tendsto_nhds.mp (normalizedDefect_limit V h)) 1 zero_lt_one
  have ha' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), cylinderArea V t = cylinderArea V 0 :=
    ha.filter_mono nhdsWithin_le_nhds
  have hh : ∀ᶠ t : ℝ in 𝓝[≠] 0, False := by
    filter_upwards [hj, hd, V.smallNormal, ha', self_mem_nhdsWithin] with t hj hd hr ha ht
    have ht0 : t ≠ 0 := ht
    have hpoint (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (y : ℝ)
        (hy : y ∈ Set.Icc (0 : ℝ) 1) :
        Real.sqrt (gramDeterminant V t x y) < projectedJacobian V t x y := by
      let z : Square := (⟨x, hx⟩, ⟨y, hy⟩)
      let j := projectedJacobian V t x y
      have hj0 : |j - 1| < 1 / 2 := by
        have hz := ContinuousMap.norm_coe_le_norm (jacobianOnSquare V t - 1) z
        have hj' : ‖jacobianOnSquare V t - 1‖ < 1 / 2 := by
          simpa only [dist_eq_norm] using hj
        have heq : (jacobianOnSquare V t - 1) z = j - 1 := rfl
        rw [heq, Real.norm_eq_abs] at hz
        exact hz.trans_lt hj'
      have hd0 : |normalizedDefect V t z - (-4)| < 1 := by
        have hz := ContinuousMap.norm_coe_le_norm (normalizedDefect V t - (-4)) z
        have hd' : ‖normalizedDefect V t - (-4)‖ < 1 := by
          simpa only [dist_eq_norm] using hd
        have heq : (normalizedDefect V t - (-4)) z = normalizedDefect V t z - (-4) := rfl
        rw [heq, Real.norm_eq_abs] at hz
        exact hz.trans_lt hd'
      let A := Real.sqrt (gramDeterminant V t x y)
      have hA : 0 ≤ A := Real.sqrt_nonneg _
      have hA2 : A ^ 2 = gramDeterminant V t x y := Real.sq_sqrt (gram_nonneg V t x y (hr x hx y hy))
      have hident := normalizedDefect_identity V ht0 z
      change t ^ 2 * normalizedDefect V t z = gramDeterminant V t x y - j ^ 2 at hident
      have htsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
      have hdefbound : normalizedDefect V t z ≤ -1 := by
        have := (abs_lt.mp hd0).2
        linarith
      have hsigned := mul_le_mul_of_nonneg_left hdefbound htsq.le
      have hA2le : A ^ 2 ≤ j ^ 2 - t ^ 2 := by linarith
      have hjs := abs_lt.mp hj0
      have hjpos : 0 < j := by linarith [hjs.1]
      change A < j
      by_contra! hnot
      have hprod := mul_nonneg (sub_nonneg.mpr hnot) (show 0 ≤ A + j by linarith)
      nlinarith
    have hlt := squareIntegral_lt (fun x y ↦ Real.sqrt (gramDeterminant V t x y))
      (projectedJacobian V t) (continuous_gram V t).sqrt (continuous_jacobian V t) hpoint
    change cylinderArea V t < _ at hlt
    rw [OMA.Mo443832Jacobian.projectedJacobian_integral] at hlt
    rw [OMA.Mo443832Jacobian.cylinderArea_initial] at ha
    exact (not_lt_of_ge ha.ge) hlt
  obtain ⟨_, hfalse⟩ := hh.exists
  exact hfalse

theorem combinedCounterexample : AreaAdditivityCounterexample := by
  refine ⟨exponential 1, exponential (-1), ?_, ?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp (1 * p.1))
    fun_prop
  · change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp ((-1) * p.1))
    fun_prop
  · exact ⟨exponentialGraph 1, exponentialGraph_smooth 1, exponentialGraph_speed 1,
      Eventually.of_forall fun t ↦ (exponentialGraph_area 1 (by norm_num) t).trans
        (exponentialGraph_area 1 (by norm_num) 0).symm⟩
  · exact ⟨exponentialGraph (-1), exponentialGraph_smooth (-1), exponentialGraph_speed (-1),
      Eventually.of_forall fun t ↦ (exponentialGraph_area (-1) (by norm_num) t).trans
        (exponentialGraph_area (-1) (by norm_num) 0).symm⟩
  · rintro ⟨V, hv, ha⟩
    exact sum_cannot_preserve_area V hv ha

end

end OMA.Mo443832Proof

theorem OMA.solution : type_of% @OMA.S_mo_443832.main :=
  OMA.Mo443832Proof.combinedCounterexample
