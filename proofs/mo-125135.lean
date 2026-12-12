import OMAStatements.S_mo_125135
import Mathlib

-- Credit: @treybeathard-jpg

namespace OMA.S_mo_125135

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal


open scoped Pointwise

private theorem om_open : IsOpen Ω := by
  exact (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_norm (by fun_prop : Continuous (fun x : E => 2 * x 0)))

private theorem om_nonempty : Ω.Nonempty := by
  refine ⟨EuclideanSpace.single 0 (1/2 : ℝ), ?_⟩
  simp [Ω]
  norm_num

private theorem om_ball : Ω ⊆ ball (0 : E) 1 :=
  fun _ hx => mem_ball_zero_iff.mpr hx.1

private theorem om_pos {x : E} (hx : x ∈ Ω) : 0 < x 0 := by
  linarith [hx.2, norm_nonneg x]

private theorem om_convex : Convex ℝ Ω := by
  intro x hx y hy a b ha hb he
  have h : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    simpa only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
      norm_add_le (a • x) (b • y)
  have hg : ∀ r s : ℝ, ‖x‖ < r → ‖y‖ < s →
      a * ‖x‖ + b * ‖y‖ < a * r + b * s := by
    intro r s hr hs
    rcases ha.eq_or_lt with ha'|ha'
    · have hb' : 0 < b := by linarith
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hr.le ha)
        (mul_lt_mul_of_pos_left hs hb')
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hr ha')
        (mul_le_mul_of_nonneg_left hs.le hb)
  constructor
  · linarith [hg _ _ hx.1 hy.1]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [hg _ _ hx.2 hy.2]

private def Scales (f : E → ℝ) (k : ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ x : E, f (r • x) = (r ^ k)⁻¹ * f x

private theorem u_scale : Scales u 1 := by
  intro r hr x
  simp only [u, PiLp.smul_apply, smul_eq_mul, pow_one]
  rw [mul_pow, mul_pow, ← mul_add]
  simp only [div_eq_mul_inv, mul_inv]
  field_simp

private theorem dx_scale {f : E → ℝ} {k : ℕ} (h : Scales f k) (i : Fin 7) :
    Scales (dx i f) (k+1) := by
  intro r hr x
  have he : (fun y => f (r • y)) = (r^k)⁻¹ • f := funext (h r hr)
  have hd := fderiv_comp_smul (f := f) (x := x) r
  rw [he, fderiv_const_smul_field] at hd
  have hh := DFunLike.congr_fun hd (EuclideanSpace.single i 1)
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul] at hh
  unfold dx
  rw [pow_succ, mul_inv, mul_comm ((r ^ k)⁻¹), mul_assoc, hh]
  exact (inv_mul_cancel_left₀ hr.ne' _).symm

private theorem dx_smooth {f : E → ℝ}
    (h : ContDiffOn ℝ ∞ f {x : E | 0 < x 0}) (i : Fin 7) :
    ContDiffOn ℝ ∞ (dx i f) {x : E | 0 < x 0} := by
  intro x hx
  have ho : IsOpen {y : E | 0 < y 0} :=
    isOpen_lt continuous_const (by fun_prop : Continuous (fun y : E => y 0))
  have hc := h.contDiffAt (ho.mem_nhds hx)
  exact ((hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).contDiffWithinAt

private theorem radial_majorant (k : ℕ) (hk : k ≤ 3) (C : ℝ) :
    IntegrableOn (fun x : E => C^2 * (‖x‖ ^ (2*k))⁻¹) (ball 0 1) := by
  apply integrableOn_ball_of_norm_le_rpow (C := C^2) (α := ((2*k : ℕ) : ℝ))
    (by simp [E]) (by simp [E]; norm_cast; omega) _ (by fun_prop)
  apply Eventually.of_forall
  intro x
  rw [Real.rpow_neg (norm_nonneg x), Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

private theorem square {f : E → ℝ} {k : ℕ} (h : Scales f k) (hk : k ≤ 3)
    (hc : ContDiffOn ℝ ∞ f {x : E | 0 < x 0}) :
    MemLp f 2 (volume.restrict Ω) := by
  let S := sphere (0:E) 1 ∩ {x : E | (1/2 : ℝ) ≤ x 0}
  have hs : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hi : S ⊆ {x : E | 0 < x 0} := fun x hx =>
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hx.2
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn (hc.continuousOn.mono hi)
  have hf : AEStronglyMeasurable f (volume.restrict Ω) :=
    (hc.continuousOn.mono (fun _ hx => om_pos hx)).aestronglyMeasurable om_open.measurableSet
  apply (memLp_two_iff_integrable_sq_norm hf).mpr
  refine ((radial_majorant k hk C).mono_set om_ball).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem om_open.measurableSet] with x hx
  have hn : x ≠ 0 := by
    intro hz
    have := om_pos hx
    simp [hz] at this
  have hp := norm_pos_iff.mpr hn
  have hS : ‖x‖⁻¹ • x ∈ S := by
    constructor
    · simp [norm_smul, hp.ne']
    · change 1/2 ≤ (‖x‖⁻¹ • x) 0
      rw [PiLp.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
      exact (le_div_iff₀ hp).mpr (by linarith [hx.2])
  have hb := hC _ hS
  have he := h ‖x‖ hp (‖x‖⁻¹ • x)
  rw [smul_inv_smul₀ hp.ne'] at he
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), he, norm_mul, Real.norm_of_nonneg (by positivity),
    mul_pow, mul_comm 2 k, pow_mul, inv_pow, mul_comm (C ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by positivity)

private theorem eighth : ¬MemLp u 8 (volume.restrict Ω) := by
  intro h
  let F := fun x : E => ‖u x‖ ^ 8
  have hi : IntegrableOn F Ω := by
    apply MemLp.integrable_norm_pow (p := 8) _ (by decide)
    norm_num
    exact h
  have hn : 0 ≤ᵐ[volume.restrict Ω] F :=
    Eventually.of_forall (fun x => pow_nonneg (norm_nonneg _) _)
  have hp : 0 < ∫ x in Ω, F x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hn hi).mpr
    refine lt_of_lt_of_le (om_open.measure_pos volume om_nonempty) (measure_mono ?_)
    intro x hx
    have h₁ := om_pos hx
    have h₂ : 0 < u x := by unfold u; positivity
    exact ⟨pow_ne_zero _ (norm_ne_zero_iff.mpr h₂.ne'), hx⟩
  have hsub : (1/2 : ℝ) • Ω ⊆ Ω := by
    rintro _ ⟨x,hx,rfl⟩
    unfold Ω
    simp only [mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    constructor <;> linarith [hx.1,hx.2]
  have hu : ∀ x, F ((1/2 : ℝ) • x) = 256 * F x := by
    intro x
    unfold F
    rw [u_scale _ (by norm_num : (0:ℝ) < 1/2), norm_mul, mul_pow]
    norm_num
  have he := Measure.setIntegral_comp_smul_of_pos volume F Ω (by norm_num : (0:ℝ) < 1/2)
  simp only [hu, integral_const_mul, smul_eq_mul] at he
  have hd : Module.finrank ℝ E = 7 := finrank_euclideanSpace_fin
  rw [hd] at he
  have hl := setIntegral_mono_set (s := (1/2:ℝ) • Ω) hi hn (Eventually.of_forall fun _ h => hsub h)
  rw [show ((1/2:ℝ)^7)⁻¹ = 128 by norm_num] at he
  linarith only [hp, he, hl]

private theorem harmonic_den_pos {x : E} (hx : 0 < x 0) :
    0 < (x 0)^2 + (x 1)^2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg _)

private theorem harmonic_pos_eventually {x : E} (hx : 0 < x 0) :
    ∀ᶠ y in 𝓝 x, 0 < y 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 7)).continuous.continuousAt.eventually
    (eventually_gt_nhds hx)

theorem smooth_u : ContDiffOn ℝ ∞ u {x : E | 0 < x 0} := by
  have h₀ : ContDiff ℝ ∞ (fun x : E => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 7)).contDiff
  have h₁ : ContDiff ℝ ∞ (fun x : E => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 7)).contDiff
  exact h₀.contDiffOn.div ((h₀.pow 2).add (h₁.pow 2)).contDiffOn
    (fun x hx => (harmonic_den_pos hx).ne')

private theorem harmonic_div_deriv {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgne : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y) ((g x ^ 2)⁻¹ • (g x • f' - f x • g')) x := by
  have h := hf.mul ((hasFDerivAt_inv hgne).comp x hg)
  have hfun : (f * (fun z : ℝ => z⁻¹) ∘ g) = (fun y => f y / g y) := by
    funext y
    exact (div_eq_mul_inv (f y) (g y)).symm
  rw [hfun] at h
  have hlin : f x • (ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp g' +
      (g x)⁻¹ • f' = (g x ^ 2)⁻¹ • (g x • f' - f x • g') := by
    ext y
    simp
    field_simp
    ring
  rw [← hlin]
  exact h

private theorem harmonic_dx_coord (i : Fin 7) {x : E} (hx : 0 < x 0) :
    dx i u x =
      (((x 0)^2 + (x 1)^2) * (if 0 = i then 1 else 0) -
        x 0 * (2 * x 0 * (if 0 = i then 1 else 0) +
          2 * x 1 * (if 1 = i then 1 else 0))) /
      ((x 0)^2 + (x 1)^2)^2 := by
  have h₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 7)).hasFDerivAt (x := x)
  have h₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 7)).hasFDerivAt (x := x)
  have hd := harmonic_div_deriv h₀ ((h₀.pow 2).add (h₁.pow 2)) (harmonic_den_pos hx).ne'
  have hd' : HasFDerivAt u _ x := hd
  unfold dx
  rw [hd'.fderiv]
  simp only [smul_apply, add_apply,
    sub_apply, EuclideanSpace.coe_proj, PiLp.single_apply,
    smul_eq_mul, Pi.add_apply]
  ring

private theorem harmonic_dx_zero {x : E} (hx : 0 < x 0) :
    dx 0 u x = ((x 1)^2 - (x 0)^2) / ((x 0)^2 + (x 1)^2)^2 := by
  rw [harmonic_dx_coord 0 hx]
  norm_num
  ring

private theorem harmonic_dx_one {x : E} (hx : 0 < x 0) :
    dx 1 u x = -(2 * x 0 * x 1) / ((x 0)^2 + (x 1)^2)^2 := by
  rw [harmonic_dx_coord 1 hx]
  norm_num
  ring

private theorem harmonic_dx_other {i : Fin 7} (h0 : i ≠ 0) (h1 : i ≠ 1)
    {x : E} (hx : 0 < x 0) : dx i u x = 0 := by
  simp [harmonic_dx_coord i hx, Ne.symm h0, Ne.symm h1]

private theorem harmonic_dxx_zero {x : E} (hx : 0 < x 0) :
    dx 0 (dx 0 u) x = (2 * (x 0)^3 - 6 * x 0 * (x 1)^2) / ((x 0)^2 + (x 1)^2)^3 := by
  have h₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 7)).hasFDerivAt (x := x)
  have h₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 7)).hasFDerivAt (x := x)
  have hd := harmonic_div_deriv ((h₁.pow 2).sub (h₀.pow 2)) (((h₀.pow 2).add (h₁.pow 2)).pow 2)
    (pow_ne_zero 2 (harmonic_den_pos hx).ne')
  have heq : dx 0 u =ᶠ[𝓝 x]
      fun y => ((y 1)^2 - (y 0)^2) / ((y 0)^2 + (y 1)^2)^2 :=
    (harmonic_pos_eventually hx).mono fun _ hy => harmonic_dx_zero hy
  change (fderiv ℝ (dx _ u) x) (EuclideanSpace.single _ 1) = _
  rw [(hd.congr_of_eventuallyEq heq).fderiv]
  simp only [smul_apply, add_apply,
    sub_apply, EuclideanSpace.coe_proj, PiLp.single_apply,
    smul_eq_mul]
  norm_num
  field_simp [(harmonic_den_pos hx).ne']
  ring

private theorem harmonic_dxx_one {x : E} (hx : 0 < x 0) :
    dx 1 (dx 1 u) x = (6 * x 0 * (x 1)^2 - 2 * (x 0)^3) / ((x 0)^2 + (x 1)^2)^3 := by
  have h₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 7)).hasFDerivAt (x := x)
  have h₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 7)).hasFDerivAt (x := x)
  have hd := harmonic_div_deriv (((h₀.const_mul 2).mul h₁).neg) (((h₀.pow 2).add (h₁.pow 2)).pow 2)
    (pow_ne_zero 2 (harmonic_den_pos hx).ne')
  have heq : dx 1 u =ᶠ[𝓝 x]
      fun y => -(2 * y 0 * y 1) / ((y 0)^2 + (y 1)^2)^2 :=
    (harmonic_pos_eventually hx).mono fun _ hy => harmonic_dx_one hy
  change (fderiv ℝ (dx _ u) x) (EuclideanSpace.single _ 1) = _
  rw [(hd.congr_of_eventuallyEq heq).fderiv]
  simp only [smul_apply, add_apply,
    sub_apply, neg_apply, EuclideanSpace.coe_proj,
    PiLp.single_apply, smul_eq_mul]
  norm_num
  field_simp [(harmonic_den_pos hx).ne']
  ring

private theorem harmonic_dxx_other {i : Fin 7} (h0 : i ≠ 0) (h1 : i ≠ 1)
    {x : E} (hx : 0 < x 0) : dx i (dx i u) x = 0 := by
  have heq : dx i u =ᶠ[𝓝 x] (fun _ => 0) :=
    (harmonic_pos_eventually hx).mono fun _ hy => harmonic_dx_other h0 h1 hy
  change (fderiv ℝ (dx i u) x) (EuclideanSpace.single i 1) = _
  rw [(hasFDerivAt_const (c := (0 : ℝ)) x).congr_of_eventuallyEq heq |>.fderiv]
  rfl

theorem harmonic {x : E} (hx : 0 < x 0) : lap u x = 0 := by
  have hsum : (∑ i : Fin 7, dx i (dx i u) x) = dx 0 (dx 0 u) x + dx 1 (dx 1 u) x := by
    rw [← Finset.sum_subset (s₁ := ({0, 1} : Finset (Fin 7))) (s₂ := Finset.univ)
      (Finset.subset_univ _)]
    · simp
    · intro i _ hi
      exact harmonic_dxx_other (fun e => hi (by simp [e])) (fun e => hi (by simp [e])) hx
  rw [lap, hsum, harmonic_dxx_zero hx, harmonic_dxx_one hx, ← add_div]
  rw [show 2 * (x 0)^3 - 6 * x 0 * (x 1)^2 + (6 * x 0 * (x 1)^2 - 2 * (x 0)^3) = 0 by ring]
  exact zero_div _

private theorem local_all {K : Set E} (hsub : K ⊆ Ω) (hK : IsCompact K) (p : ℝ≥0∞) :
    MemLp u p (volume.restrict K) := by
  have h : ContinuousOn u K := smooth_u.continuousOn.mono (fun _ hx => om_pos (hsub hx))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn h
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  exact MemLp.of_bound (h.aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_mem hK.measurableSet).mono hC)

end OMA.S_mo_125135

open OMA.S_mo_125135 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_125135.main := by
  refine ⟨om_open, om_nonempty, om_convex, Metric.isBounded_ball.subset om_ball,
    smooth_u.mono (fun _ hx => om_pos hx), square u_scale (by decide) smooth_u,
    fun i => square (dx_scale u_scale i) (by decide) (dx_smooth smooth_u i),
    fun i j => square (dx_scale (dx_scale u_scale i) j) (by decide)
      (dx_smooth (dx_smooth smooth_u i) j), fun _ hx => harmonic (om_pos hx),
    ?_, fun K hk hK => local_all hk hK, eighth⟩
  refine ⟨fun _ => 0, MemLp.zero, ?_⟩
  intro φ _ _ _
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem om_open.measurableSet] with x hx
  simp [harmonic (om_pos hx)]
