import OMAStatements.S_mo_401707
import Mathlib

/-!
Counterexample (Pietro Majer's indicator idea): `φ(x) = ‖x‖² - 1` on the annulus
`W = {1/2 ≤ ‖x‖ ≤ 2}`, and `f` the indicator of the arc `T = {(cos θ, sin θ) : θ ∈ [0, 1]}` of the
unit circle. `T` is Lebesgue-null, so `f ∈ L¹`. For `t ≠ 0` the level set `{φ = t}` misses `T`
and the integral is `0`, while on `{φ = 0}` it is `μH¹(T) ∈ (0, ∞)`: `T` is the image of `[0, 1]`
under a 1-Lipschitz map, and its projection to the second coordinate covers `[0, sin 1]`.
-/

open OMA.S_mo_401707
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace PF12_mo_401707

abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def γ (θ : ℝ) : E := !₂[Real.cos θ, Real.sin θ]

theorem γ_norm (θ : ℝ) : ‖γ θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [γ, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

theorem γ_lip : LipschitzWith 1 γ := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [EuclideanSpace.dist_eq]
  simp only [γ, Fin.sum_univ_two, NNReal.coe_one, one_mul, Real.dist_eq, sq_abs]
  simp
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have hc := Real.one_sub_sq_div_two_le_cos (x := a - b)
  rw [Real.cos_sub] at hc
  nlinarith [Real.cos_sq_add_sin_sq a, Real.cos_sq_add_sin_sq b]

def T : Set E := γ '' Icc 0 1

theorem T_sphere : T ⊆ Metric.sphere (0 : E) 1 := by
  rintro _ ⟨θ, -, rfl⟩
  simp [γ_norm]

theorem T_lt_top : μH[1] T < ⊤ := by
  calc μH[1] T ≤ ((1 : NNReal) : ENNReal) ^ (1 : ℝ) * μH[1] (Icc (0 : ℝ) 1) :=
        γ_lip.hausdorffMeasure_image_le zero_le_one _
    _ < ⊤ := by simp

theorem T_pos : 0 < μH[1] T := by
  have hπ : LipschitzWith 1 (fun x : E => x 1) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa using PiLp.dist_apply_le x y 1
  have hsub : Icc 0 (Real.sin 1) ⊆ (fun x : E => x 1) '' T := by
    intro y hy
    obtain ⟨θ, hθ, rfl⟩ := intermediate_value_Icc (zero_le_one' ℝ)
      Real.continuous_sin.continuousOn (by simpa using hy)
    exact ⟨γ θ, ⟨θ, hθ, rfl⟩, by simp [γ]⟩
  have h1 := hπ.hausdorffMeasure_image_le zero_le_one T
  have h2 := measure_mono (μ := μH[1]) hsub
  have h3 : μH[1] (Icc 0 (Real.sin 1)) = ENNReal.ofReal (Real.sin 1 - 0) := by
    rw [hausdorffMeasure_real, Real.volume_Icc]
  rw [h3] at h2
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have : (0 : ENNReal) < ENNReal.ofReal (Real.sin 1 - 0) := by simp [hs]
  have := this.trans_le (h2.trans h1)
  simpa using this

end PF12_mo_401707

open PF12_mo_401707

theorem OMA.solution : type_of% @OMA.S_mo_401707.main := by
  intro H
  let φ : E → ℝ := fun x => ‖x‖ ^ 2 - 1
  let W : Set E := {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  let f : E → ℝ := T.indicator 1
  have hTc : IsCompact T := isCompact_Icc.image γ_lip.continuous
  have hTm : MeasurableSet T := hTc.isClosed.measurableSet
  have hφT : ∀ x ∈ T, φ x = 0 := fun x hx => by
    have := T_sphere hx
    simp only [mem_sphere_iff_norm, sub_zero] at this
    simp [φ, this]
  have hWc : IsCompact W := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : E)) (r := 2)).subset fun x hx => ?_
      simpa using hx.2
  have hint : φ ⁻¹' {0} ⊆ interior W := by
    intro x hx
    have hx1 : ‖x‖ = 1 := by
      have h : ‖x‖ ^ 2 - 1 = 0 := hx
      nlinarith [norm_nonneg x]
    rw [mem_interior_iff_mem_nhds]
    have hU : IsOpen {y : E | 1 / 2 < ‖y‖ ∧ ‖y‖ < 2} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    refine Filter.mem_of_superset (hU.mem_nhds ⟨by rw [hx1]; norm_num, by rw [hx1]; norm_num⟩) ?_
    exact fun y hy => ⟨hy.1.le, hy.2.le⟩
  have hcd : ContDiffOn ℝ 1 φ W := ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn
  have hfd : ∀ x ∈ W, fderiv ℝ φ x ≠ 0 := by
    intro x hx h
    have hd : HasFDerivAt φ (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
    rw [hd.fderiv] at h
    have := congrArg (fun L : E →L[ℝ] ℝ => L x) h
    simp at this
    have h1 := hx.1
    rw [this, norm_zero] at h1
    norm_num at h1
  have hlev : ∀ t : ℝ, |t| < 1 / 2 → φ ⁻¹' {t} ⊆ W := by
    intro t ht x hx
    have h : ‖x‖ ^ 2 - 1 = t := hx
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    constructor <;> nlinarith [norm_nonneg x]
  have hf : Integrable f := by
    have hnull : volume T = 0 :=
      measure_mono_null T_sphere (Measure.addHaar_sphere volume (0 : E) 1)
    refine (integrable_zero E ℝ volume).congr ?_
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hnull
    by_contra h
    exact hx (by simp [f, h])
  have hlim := H φ W ⟨γ 0, hφT _ ⟨0, by simp, rfl⟩⟩ hWc hint hcd hfd ⟨1 / 2, by norm_num, hlev⟩ f hf
  have hzero : ∀ t ≠ (0 : ℝ), ∫ x in φ ⁻¹' {t}, f x ∂μH[1] = 0 := by
    intro t ht
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hxT : x ∉ T := fun hxT => ht (by rw [← hφT x hxT]; exact hx.symm)
    simp [f, hxT]
  have hval : ∫ x in φ ⁻¹' {0}, f x ∂μH[1] = (μH[1] T).toReal := by
    rw [integral_indicator_one hTm, measureReal_def, Measure.restrict_apply hTm,
      inter_eq_left.2 (show T ⊆ φ ⁻¹' {0} from fun x hx => hφT x hx)]
  have hconst : Tendsto (fun t : ℝ => ∫ x in φ ⁻¹' {t}, f x ∂μH[1]) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hzero t ht).symm)
  have heq := tendsto_nhds_unique hlim hconst
  rw [hval] at heq
  exact (ENNReal.toReal_pos T_pos.ne' T_lt_top.ne).ne' heq
