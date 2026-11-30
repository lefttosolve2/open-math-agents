import OMAStatements.S_arxiv_2205_12582

open OMA.S_arxiv_2205_12582 Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

/-!
The witness is a disk in the plane x₀ - y = d. It has positive
hyperbolic mean curvature 1/√2 with the normal pointing to increased
x₀ - y. For the constant function 1, the bulk integrand is -d/√2.
Horizontal translation preserves the area and boundary length, so
d can be chosen to make the full left side negative.
-/

private def planeNormal : Ambient 2 := basis (n := 2) 0 - basis (n := 2) 2

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)
private abbrev E₃ := Ambient 2
private def coord (i : Fin 3) : E₃ →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i

@[simp] private theorem coord_apply (i : Fin 3) (x : E₃) : coord i x = x i := rfl
@[simp] private theorem bas_apply (i j : Fin 3) :
    (basis (n := 2) i) j = if j = i then 1 else 0 := by
  simp [basis, eq_comm]

private def eqPlane (d : ℝ) (x : E₃) : ℝ := coord 0 x - coord 2 x - d

private def diskCut (x : E₃) : ℝ := 1 - (coord 1 x)^2 - 2 * (coord 2 x - 2)^2

private def above : Set E₃ := {x | 0 < coord 2 x}

private theorem sqrt_two_pos : 0 < Real.sqrt 2 := by positivity

private theorem sqrt_two_sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)

private theorem planeNormal0 : planeNormal 0 = 1 := by
  rw [planeNormal, PiLp.sub_apply, bas_apply, bas_apply]
  simp [show (0 : Fin 3) ≠ 2 by decide]
private theorem planeNormal1 : planeNormal 1 = 0 := by
  rw [planeNormal, PiLp.sub_apply, bas_apply, bas_apply]
  simp [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide]
private theorem planeNormal2 : planeNormal 2 = -1 := by
  rw [planeNormal, PiLp.sub_apply, bas_apply, bas_apply]
  simp [show (2 : Fin 3) ≠ 0 by decide]

private theorem planeNorm : ‖planeNormal‖ = Real.sqrt 2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, sqrt_two_sq]
  norm_num [planeNormal0, planeNormal1, planeNormal2]

private theorem gradPlane (d : ℝ) (x : E₃) : gradient (eqPlane d) x = planeNormal := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd := ((coord 0).hasFDerivAt (x := x)).sub (coord 2).hasFDerivAt |>.sub_const d
  have he : InnerProductSpace.toDual ℝ E₃ planeNormal = coord 0 - coord 2 := by
    apply ContinuousLinearMap.ext
    intro y
    rw [InnerProductSpace.toDual_apply_apply]
    simp [planeNormal, inner_sub_left, basis, EuclideanSpace.inner_single_left]
  rw [he]
  exact hd

private theorem gradCut (x : E₃) : gradient diskCut x =
    (-2 * x 1) • basis (n := 2) 1 + (-4 * (x 2 - 2)) • basis (n := 2) 2 := by
  apply (InnerProductSpace.toDual ℝ E₃).injective
  rw [toDual_gradient]
  have h1 := (coord 1).hasFDerivAt.pow 2 (x := x)
  have h2 := ((coord 2).hasFDerivAt.sub_const 2).pow 2 (x := x)
  have hd := (h1.const_sub 1).sub (h2.const_mul 2)
  change HasFDerivAt diskCut _ x at hd
  rw [hd.fderiv]
  apply ContinuousLinearMap.ext
  intro y
  rw [InnerProductSpace.toDual_apply_apply]
  simp [inner_add_left, real_inner_smul_left, basis, EuclideanSpace.inner_single_left]
  ring

private theorem disc_boundary_regular (d : ℝ) (x : E₃) (hx : diskCut x = 0)
    (a b : ℝ) (h : a • gradient (eqPlane d) x + b • gradient diskCut x = 0) :
    a = 0 ∧ b = 0 := by
  rw [gradPlane, gradCut] at h
  have h0 := congrArg (fun v : E₃ => v 0) h
  have h1 := congrArg (fun v : E₃ => v 1) h
  have h2 := congrArg (fun v : E₃ => v 2) h
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1 h2
  norm_num [planeNormal0, bas_apply, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide] at h0
  norm_num [planeNormal1, bas_apply, show (1 : Fin 3) ≠ 2 by decide] at h1
  norm_num [planeNormal2, bas_apply, show (2 : Fin 3) ≠ 1 by decide, h0] at h2
  refine ⟨h0, ?_⟩
  by_contra hb
  have hx1 : x 1 = 0 := h1.resolve_left hb
  have hx2 : x 2 = 2 := sub_eq_zero.mp (h2.resolve_left hb)
  norm_num [diskCut, hx1, hx2] at hx

private def disk : Set E₂ := Metric.closedBall 0 1
private def rim : Set E₂ := Metric.sphere 0 1

private def param (d : ℝ) (p : E₂) : E₃ :=
  WithLp.toLp 2 ![d + (2 + p 1 / Real.sqrt 2), p 0, 2 + p 1 / Real.sqrt 2]

@[simp] private theorem param0 (d : ℝ) (p : E₂) :
    param d p 0 = d + (2 + p 1 / Real.sqrt 2) := rfl
@[simp] private theorem param1 (d : ℝ) (p : E₂) : param d p 1 = p 0 := rfl
@[simp] private theorem param2 (d : ℝ) (p : E₂) :
    param d p 2 = 2 + p 1 / Real.sqrt 2 := rfl

private theorem param_isometry (d : ℝ) : Isometry (param d) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, param0, param1, param2]
  have h : (x 1 / Real.sqrt 2 - y 1 / Real.sqrt 2)^2 = (x 1 - y 1)^2 / 2 := by
    rw [← sub_div, div_pow, sqrt_two_sq]
  have h' : d + (2 + x 1 / Real.sqrt 2) - (d + (2 + y 1 / Real.sqrt 2)) =
      x 1 / Real.sqrt 2 - y 1 / Real.sqrt 2 := by ring
  have h'' : 2 + x 1 / Real.sqrt 2 - (2 + y 1 / Real.sqrt 2) =
      x 1 / Real.sqrt 2 - y 1 / Real.sqrt 2 := by ring
  rw [h', h'', h]
  ring

private theorem disk_desc (p : E₂) :
    p ∈ disk ↔ (p 0)^2 + (p 1)^2 ≤ 1 := by
  rw [disk, Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ)),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow]

private theorem rim_desc (p : E₂) :
    p ∈ rim ↔ (p 0)^2 + (p 1)^2 = 1 := by
  rw [rim, Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ)),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow]

private theorem height_param (d : ℝ) (p : E₂) (hp : p ∈ disk) :
    1 ≤ height (n := 2) (param d p) ∧ height (n := 2) (param d p) ≤ 3 := by
  have h := (disk_desc p).mp hp
  have hb : -(1 : ℝ) ≤ p 1 ∧ p 1 ≤ 1 := by
    constructor <;> nlinarith only [h, sq_nonneg (p 0), sq_nonneg (p 1 + 1), sq_nonneg (p 1 - 1)]
  have hr : 1 ≤ Real.sqrt 2 := by
    nlinarith only [sqrt_two_sq, sqrt_two_pos]
  change 1 ≤ 2 + p 1 / Real.sqrt 2 ∧ 2 + p 1 / Real.sqrt 2 ≤ 3
  constructor
  · have h := (le_div_iff₀ sqrt_two_pos).mpr (show (-1 : ℝ)*Real.sqrt 2 ≤ p 1 by linarith only [hb.1,hr])
    linarith only [h]
  · have h := (div_le_iff₀ sqrt_two_pos).mpr (show p 1 ≤ 1*Real.sqrt 2 by linarith only [hb.2,hr])
    linarith only [h]

private theorem cut_param (d : ℝ) (p : E₂) : diskCut (param d p) = 1 - (p 0)^2 - (p 1)^2 := by
  simp only [diskCut, coord_apply, param1, param2]
  rw [show 2 + p 1 / Real.sqrt 2 - 2 = p 1 / Real.sqrt 2 by ring, div_pow, sqrt_two_sq]
  ring

private def unparam (x : E₃) : E₂ := WithLp.toLp 2 ![x 1, (x 2 - 2)*Real.sqrt 2]

@[simp] private theorem unparam0 (x : E₃) : unparam x 0 = x 1 := rfl
@[simp] private theorem unparam1 (x : E₃) : unparam x 1 = (x 2 - 2)*Real.sqrt 2 := rfl

private theorem param_left (d : ℝ) (x : E₃) (hx : eqPlane d x = 0) :
    param d (unparam x) = x := by
  ext i
  fin_cases i
  · change d + (2 + ((x 2 - 2)*Real.sqrt 2)/Real.sqrt 2) = x 0
    rw [mul_div_cancel_right₀ _ sqrt_two_pos.ne']
    simp only [eqPlane, coord_apply] at hx
    linarith only [hx]
  · rfl
  · change 2 + ((x 2 - 2)*Real.sqrt 2)/Real.sqrt 2 = x 2
    rw [mul_div_cancel_right₀ _ sqrt_two_pos.ne']
    ring

private theorem param_level (d : ℝ) (p : E₂) : eqPlane d (param d p) = 0 := by
  simp only [eqPlane, coord_apply, param0, param2]
  ring

private theorem carrier_eq (d : ℝ) :
    {x ∈ above | eqPlane d x = 0 ∧ 0 ≤ diskCut x} = param d '' disk := by
  ext x
  constructor
  · rintro ⟨_, hl, hc⟩
    refine ⟨unparam x, (disk_desc _).mpr ?_, param_left d x hl⟩
    rw [← param_left d x hl, cut_param] at hc
    linarith only [hc]
  · rintro ⟨p,hp,rfl⟩
    refine ⟨?_,param_level d p,?_⟩
    · have hb := (height_param d p hp).1
      change 0 < height (n := 2) (param d p)
      linarith only [hb]
    · rw [cut_param]
      linarith only [(disk_desc p).mp hp]

private def patch (d : ℝ) : Surface 2 where
  neighborhood := above
  open_neighborhood := isOpen_lt continuous_const (coord 2).continuous
  positive_height := fun _ h => h
  level := eqPlane d
  cut := diskCut
  smooth_level := by unfold eqPlane; fun_prop
  smooth_cut := by unfold diskCut; fun_prop
  regular_level := by
    intro x _ _ h
    rw [gradPlane] at h
    have h' := congrArg (fun q : E₃ => q 0) h
    norm_num [planeNormal0, PiLp.zero_apply] at h'
  regular_boundary := fun x _ _ hc a b h => disc_boundary_regular d x hc a b h
  compact_surface := by
    rw [carrier_eq]
    exact (isCompact_closedBall 0 1).image (param_isometry d).continuous

private theorem carrier_patch (d : ℝ) : carrier (patch d) = param d '' disk :=
  carrier_eq d

private theorem boundary_patch (d : ℝ) : boundary (patch d) = param d '' rim := by
  ext x
  constructor
  · rintro ⟨_, hl,hc⟩
    refine ⟨unparam x, (rim_desc _).mpr ?_, param_left d x hl⟩
    change diskCut x = 0 at hc
    rw [← param_left d x hl, cut_param] at hc
    linarith only [hc]
  · rintro ⟨p,hp,rfl⟩
    have hd := (disk_desc p).mpr ((rim_desc p).mp hp).le
    refine ⟨?_, param_level d p, ?_⟩
    · have hb := (height_param d p hd).1
      change 0 < height (n := 2) (param d p)
      linarith only [hb]
    · change diskCut (param d p) = 0
      rw [cut_param]
      linarith only [(rim_desc p).mp hp]


private theorem measurable_density (k : ℕ) : Measurable (density (n := 2) k) := by
  unfold density height
  change Measurable (fun x : E₃ => ENNReal.ofReal (((coord 2) x)⁻¹ ^ k))
  exact ((coord 2).continuous.measurable.inv.pow_const k).ennreal_ofReal

private theorem mass_param (d : ℝ) (k : ℕ) {s : Set E₂} (hs : IsCompact s) :
    (μHE[k].withDensity (density (n := 2) k)) (param d '' s) =
      ∫⁻ x in s, density k (param d x) ∂(μHE[k] : Measure E₂) := by
  let h := param_isometry d
  have hm : Measurable (param d) := h.continuous.measurable
  have hI : MeasurableSet (param d '' s) := (hs.image h.continuous).measurableSet
  have hsub : param d '' s ⊆ range (param d) := image_subset_range _ _
  rw [withDensity_apply _ hI]
  have hr : (μHE[k] : Measure E₃).restrict (param d '' s) =
      (Measure.map (param d) (μHE[k] : Measure E₂)).restrict (param d '' s) := by
    rw [h.map_euclideanHausdorffMeasure, Measure.restrict_restrict hI, inter_eq_left.mpr hsub]
  rw [hr, Measure.restrict_map hm hI, preimage_image_eq _ h.injective,
    lintegral_map (measurable_density k) hm]

private theorem area_mass (d : ℝ) :
    area (patch d) univ =
      ∫⁻ x in disk, density 2 (param 0 x) ∂(volume : Measure E₂) := by
  rw [area, Measure.restrict_apply_univ, carrier_patch, mass_param d 2 (s := disk) (isCompact_closedBall 0 1),
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  rfl

private theorem boundary_mass (d : ℝ) :
    boundaryArea (patch d) univ = boundaryArea (patch 0) univ := by
  simp only [boundaryArea, Measure.restrict_apply_univ, boundary_patch]
  rw [mass_param d _ (s := rim) (isCompact_sphere 0 1), mass_param 0 _ (s := rim) (isCompact_sphere 0 1)]
  rfl

private theorem area_mass_bounds (d : ℝ) :
    0 < area (patch d) univ ∧ area (patch d) univ < ∞ := by
  rw [area_mass]
  let μ : Measure E₂ := volume.restrict disk
  have hmem : ∀ᵐ x ∂μ, x ∈ disk := ae_restrict_mem measurableSet_closedBall
  have htop : ∀ᵐ x ∂μ, density 2 (param 0 x) ≤ 1 := by
    filter_upwards [hmem] with x hx
    have ht := (height_param 0 x hx).1
    unfold density
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  have hbot : ∀ᵐ x ∂μ, ENNReal.ofReal (1/9 : ℝ) ≤ density 2 (param 0 x) := by
    filter_upwards [hmem] with x hx
    obtain ⟨h1,h3⟩ := height_param 0 x hx
    have hh : (3 : ℝ)⁻¹ ≤ (height (n := 2) (param 0 x))⁻¹ :=
      (inv_le_inv₀ (by norm_num : 0 < (3 : ℝ)) (by linarith only [h1])).mpr h3
    apply ENNReal.ofReal_le_ofReal
    have hpow := pow_le_pow_left₀ (by norm_num : 0 ≤ (3 : ℝ)⁻¹) hh 2
    norm_num at hpow
    simpa only [inv_pow] using hpow
  have hu : μ univ = (volume : Measure E₂) disk := Measure.restrict_apply_univ disk
  have hpos : 0 < μ univ := by
    rw [hu]
    exact Metric.measure_closedBall_pos volume 0 zero_lt_one
  have hfinite : μ univ < ∞ := by
    rw [hu]
    exact measure_closedBall_lt_top
  constructor
  · have hi := lintegral_mono_ae hbot
    rw [lintegral_const] at hi
    exact (ENNReal.mul_pos (by positivity) hpos.ne').trans_le hi
  · have hi := lintegral_mono_ae htop
    rw [lintegral_const, one_mul] at hi
    exact hi.trans_lt hfinite

private theorem patch_normal (d : ℝ) :
    normal (patch d) = fun _ => (Real.sqrt 2)⁻¹ • planeNormal := by
  funext x
  change ‖gradient (eqPlane d) x‖⁻¹ • gradient (eqPlane d) x = _
  rw [gradPlane, planeNorm]

private theorem patch_mean (d : ℝ) (x : E₃) :
    mean (patch d) x = (Real.sqrt 2)⁻¹ := by
  rw [mean, patch_normal]
  simp [height, PiLp.smul_apply, planeNormal2, smul_eq_mul]

private theorem inner_plane (x : E₃) : ⟪x, planeNormal⟫ = x 0 - x 2 := by
  rw [real_inner_comm]
  simp [planeNormal, inner_sub_left, basis, EuclideanSpace.inner_single_left]

private theorem patch_integrand (d : ℝ) {x : E₃} (hx : x ∈ carrier (patch d)) :
    radial (n := 2) x * Real.sqrt ((1 : ℝ)^2 * (mean (patch d) x)^2 +
      (tangentGradSize (patch d) (fun _ => 1) x)^2) -
      normalDerivative (patch d) (fun _ => 1) x = -d / Real.sqrt 2 := by
  have hlevel : x 0 - x 2 = d := by
    have hh : eqPlane d x = 0 := hx.2.1
    simp only [eqPlane, coord_apply] at hh
    linarith only [hh]
  have hpos : 0 ≤ (Real.sqrt 2)⁻¹ := (inv_pos.mpr sqrt_two_pos).le
  rw [patch_mean, tangentGradSize, normalDerivative, patch_normal]
  simp only [gradient_fun_const, inner_zero_left, zero_smul, sub_zero, norm_zero, mul_zero,
    one_pow, one_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
    Real.sqrt_sq hpos, fderiv_const_apply, zero_apply, zero_add,
    real_inner_smul_right, inner_plane, hlevel]
  simp only [height, PiLp.smul_apply, show Fin.last 2 = 2 by decide, planeNormal2, smul_eq_mul]
  ring

private theorem patch_lhs (d : ℝ) :
    lhs (patch d) (fun _ => 1) =
      (-d / Real.sqrt 2) * (area (patch 0)).real univ + (boundaryArea (patch 0)).real univ := by
  have hmeas : MeasurableSet (carrier (patch d)) := (patch d).compact_surface.measurableSet
  have hrewrite : (∫ x, radial (n := 2) x * Real.sqrt ((1 : ℝ)^2 * (mean (patch d) x)^2 +
        (tangentGradSize (patch d) (fun _ => 1) x)^2) -
        normalDerivative (patch d) (fun _ => 1) x ∂area (patch d)) =
      ∫ _ : E₃, (-d / Real.sqrt 2) ∂area (patch d) := by
    apply integral_congr_ae
    apply (ae_restrict_mem hmeas).mono
    intro x hx
    exact patch_integrand d hx
  rw [lhs, hrewrite, integral_const, integral_const]
  simp only [smul_eq_mul, Measure.real, area_mass, boundary_mass, one_mul, mul_comm]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_12582.main) := by
  intro h
  obtain ⟨C,hC,h⟩ := h 2 (by decide)
  let A := (area (patch 0)).real univ
  let B := (boundaryArea (patch 0)).real univ
  have hA : 0 < A := ENNReal.toReal_pos (area_mass_bounds 0).1.ne' (area_mass_bounds 0).2.ne
  let d := (B + 1) * Real.sqrt 2 / A
  have hn : lhs (patch d) (fun _ => 1) = -1 := by
    rw [patch_lhs]
    change (-d / Real.sqrt 2) * A + B = -1
    dsimp [d]
    field_simp [sqrt_two_pos.ne', hA.ne']
    ring
  have hi := h (patch d) (fun _ => 1) contDiffOn_const (fun _ _ => zero_lt_one)
  rw [hn] at hi
  have hh : 0 ≤ C * (∫ x : E₃, (1 : ℝ) ^ ((2 : ℝ) / ((2 : ℝ) - 1)) ∂area (patch d)) ^
        (((2 : ℝ) - 1) / (2 : ℝ)) := by
    exact mul_nonneg hC.le (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
  exact (not_le_of_gt (by norm_num : (-1 : ℝ) < 0)) (hh.trans hi)
