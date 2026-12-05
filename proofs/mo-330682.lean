import OMAStatements.S_mo_330682

/-!
Proof of OMA.S_mo_330682 (Almost-everywhere second partial derivative of an absolute value).

For fixed `y : Fin n → ℝ`, the inside function `u y z` is `C^3` (hence `C^2`) in `z`.
Let `N` be the Borel set of `(z, y)` where `u y z = 0` and `∂_z u y z ≠ 0`.
Each section `N_y` consists of isolated zeros of `u y` and is therefore countable, hence
Lebesgue-null; Tonelli (`Measure.prod_apply_symm`) yields `(volume.prod volume) N = 0`.
Outside `N`, either `u y z ≠ 0` (so `|u y|` agrees locally with `±u y`), or `u y z = 0` and
`(u y)' z = 0`, in which case `(u y)'' z ≠ 0` gives constant local sign for `u y`, while
`(u y)'' z = 0` gives `|(deriv |u y|) w| ≤ |(u y)' w| = o(|w - z|)` everywhere.
-/

namespace OMA.S_mo_330682_proof

open MeasureTheory Filter
open scoped Topology

private lemma not_diff_abs_at_simple_zero {u : ℝ → ℝ} {w : ℝ}
    (hu : DifferentiableAt ℝ u w) (h0 : u w = 0) (hd : deriv u w ≠ 0) :
    ¬ DifferentiableAt ℝ (fun t => |u t|) w := by
  intro hdiff
  have hd_slope : Tendsto (fun t => |u t| / (t - w)) (𝓝[≠] w) (𝓝 (deriv (fun t => |u t|) w)) := by
    have h : Tendsto (fun t => slope (fun s => |u s|) w t) (𝓝[≠] w)
        (𝓝 (deriv (fun t => |u t|) w)) := hdiff.hasDerivAt.tendsto_slope
    simpa only [slope_def_field, h0, abs_zero, sub_zero] using h
  have hu_slope : Tendsto (fun t => u t / (t - w)) (𝓝[≠] w) (𝓝 (deriv u w)) := by
    have h : Tendsto (fun t => slope u w t) (𝓝[≠] w) (𝓝 (deriv u w)) :=
      hu.hasDerivAt.tendsto_slope
    simpa only [slope_def_field, h0, abs_zero, sub_zero] using h
  have hIoi_le : 𝓝[>] w ≤ 𝓝[≠] w := nhdsWithin_mono w (Set.subset_compl_singleton_iff.mpr (lt_irrefl w))
  have hIio_le : 𝓝[<] w ≤ 𝓝[≠] w := nhdsWithin_mono w (Set.subset_compl_singleton_iff.mpr (lt_irrefl w))
  have hgt_lim : Tendsto (fun t => |u t| / (t - w)) (𝓝[>] w) (𝓝 (|deriv u w|)) := by
    have h1 : Tendsto (fun t => |u t| / (t - w)) (𝓝[>] w)
        (𝓝 (if 0 < deriv u w then deriv u w else -deriv u w)) := by
      rcases lt_or_gt_of_ne hd with hneg | hpos
      · simp only [not_lt.mpr hneg.le, ↓reduceIte]
        have hev : ∀ᶠ t in 𝓝[>] w, -(u t / (t - w)) = |u t| / (t - w) := by
          have hmem := (hu_slope.mono_left hIoi_le).eventually (eventually_lt_nhds hneg)
          filter_upwards [hmem, self_mem_nhdsWithin] with t ht htw
          have htw_pos : 0 < t - w := sub_pos.mpr htw
          have hut_neg : u t < 0 := by
            have := mul_neg_of_neg_of_pos ht htw_pos
            rwa [div_mul_cancel₀ _ htw_pos.ne'] at this
          rw [abs_of_neg hut_neg, neg_div]
        exact (hu_slope.neg.mono_left hIoi_le).congr' hev
      · simp only [hpos, ↓reduceIte]
        have hev : ∀ᶠ t in 𝓝[>] w, u t / (t - w) = |u t| / (t - w) := by
          have hmem := (hu_slope.mono_left hIoi_le).eventually (eventually_gt_nhds hpos)
          filter_upwards [hmem, self_mem_nhdsWithin] with t ht htw
          have htw_pos : 0 < t - w := sub_pos.mpr htw
          have hut_pos : 0 < u t := by
            have := mul_pos ht htw_pos
            rwa [div_mul_cancel₀ _ htw_pos.ne'] at this
          rw [abs_of_pos hut_pos]
        exact (hu_slope.mono_left hIoi_le).congr' hev
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · simpa [not_lt.mpr hneg.le, abs_of_neg hneg] using h1
    · simpa [hpos, abs_of_pos hpos] using h1
  have hlt_lim : Tendsto (fun t => |u t| / (t - w)) (𝓝[<] w) (𝓝 (-|deriv u w|)) := by
    have h1 : Tendsto (fun t => |u t| / (t - w)) (𝓝[<] w)
        (𝓝 (if 0 < deriv u w then -deriv u w else deriv u w)) := by
      rcases lt_or_gt_of_ne hd with hneg | hpos
      · simp only [not_lt.mpr hneg.le, ↓reduceIte]
        have hev : ∀ᶠ t in 𝓝[<] w, u t / (t - w) = |u t| / (t - w) := by
          have hmem := (hu_slope.mono_left hIio_le).eventually (eventually_lt_nhds hneg)
          filter_upwards [hmem, self_mem_nhdsWithin] with t ht htw
          have htw_neg : t - w < 0 := sub_neg.mpr htw
          have hut_pos : 0 < u t := by
            have := mul_pos_of_neg_of_neg ht htw_neg
            rwa [div_mul_cancel₀ _ htw_neg.ne] at this
          rw [abs_of_pos hut_pos]
        exact (hu_slope.mono_left hIio_le).congr' hev
      · simp only [hpos, ↓reduceIte]
        have hev : ∀ᶠ t in 𝓝[<] w, -(u t / (t - w)) = |u t| / (t - w) := by
          have hmem := (hu_slope.mono_left hIio_le).eventually (eventually_gt_nhds hpos)
          filter_upwards [hmem, self_mem_nhdsWithin] with t ht htw
          have htw_neg : t - w < 0 := sub_neg.mpr htw
          have hut_neg : u t < 0 := by
            have := mul_neg_of_pos_of_neg ht htw_neg
            rwa [div_mul_cancel₀ _ htw_neg.ne] at this
          rw [abs_of_neg hut_neg, neg_div]
        exact (hu_slope.neg.mono_left hIio_le).congr' hev
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · simpa [not_lt.mpr hneg.le, abs_of_neg hneg] using h1
    · simpa [hpos, abs_of_pos hpos] using h1
  have eq1 : deriv (fun t => |u t|) w = |deriv u w| :=
    tendsto_nhds_unique (hd_slope.mono_left hIoi_le) hgt_lim
  have eq2 : deriv (fun t => |u t|) w = -|deriv u w| :=
    tendsto_nhds_unique (hd_slope.mono_left hIio_le) hlt_lim
  have : |deriv u w| = 0 := by linarith
  exact hd (abs_eq_zero.mp this)

private lemma abs_deriv_le_deriv {u : ℝ → ℝ} (hu : Differentiable ℝ u) (w : ℝ) :
    |deriv (fun t => |u t|) w| ≤ |deriv u w| := by
  rcases lt_trichotomy (u w) 0 with hneg | h0 | hpos
  · have hev : (fun t => |u t|) =ᶠ[𝓝 w] (fun t => -u t) := by
      filter_upwards [(hu.continuous.continuousAt.eventually (eventually_lt_nhds hneg))] with t ht
      exact abs_of_neg ht
    rw [hev.deriv_eq, deriv.fun_neg, abs_neg]
  · by_cases hd : deriv u w = 0
    · have hzero : HasDerivAt (fun t => |u t|) 0 w := by
        rw [hasDerivAt_iff_tendsto]
        have hu0 : HasDerivAt u 0 w := hd ▸ (hu w).hasDerivAt
        rw [hasDerivAt_iff_tendsto] at hu0
        have heq : (fun t : ℝ => ‖t - w‖⁻¹ * ‖|u t| - |u w| - (t - w) • (0 : ℝ)‖) =
            fun t : ℝ => ‖t - w‖⁻¹ * ‖u t - u w - (t - w) • (0 : ℝ)‖ := by
          ext t
          simp [h0]
        rw [heq]
        exact hu0
      rw [hzero.deriv, abs_zero]
      exact abs_nonneg _
    · have hnd := not_diff_abs_at_simple_zero (hu w) h0 hd
      rw [deriv_zero_of_not_differentiableAt hnd, abs_zero]
      exact abs_nonneg _
  · have hev : (fun t => |u t|) =ᶠ[𝓝 w] u := by
      filter_upwards [(hu.continuous.continuousAt.eventually (eventually_gt_nhds hpos))] with t ht
      exact abs_of_pos ht
    rw [hev.deriv_eq]

private lemma abs_twice_diff {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) {z : ℝ}
    (hz : u z = 0 → deriv u z = 0) :
    DifferentiableAt ℝ (fun t => |u t|) z ∧
      DifferentiableAt ℝ (deriv (fun t => |u t|)) z := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hud : Differentiable ℝ (deriv u) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp
      (show ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) u from hu)).2.2.differentiable (by norm_num)
  rcases lt_trichotomy (u z) 0 with hneg | h0 | hpos
  · have hev : (fun t => |u t|) =ᶠ[𝓝 z] (fun t => -u t) := by
      filter_upwards [hu.continuous.continuousAt.eventually (eventually_lt_nhds hneg)] with t ht
      exact abs_of_neg ht
    have hev_d : deriv (fun t => |u t|) =ᶠ[𝓝 z] (fun t => -deriv u t) := by
      filter_upwards [hev.eventuallyEq_nhds] with t ht
      rw [ht.deriv_eq, deriv.fun_neg]
    refine ⟨?_, ?_⟩
    · exact (hu1 z).neg.congr_of_eventuallyEq hev
    · exact (hud z).neg.congr_of_eventuallyEq hev_d
  · have hdz : deriv u z = 0 := hz h0
    have hdiff1 : HasDerivAt (fun t => |u t|) 0 z := by
      rw [hasDerivAt_iff_tendsto]
      have hu0 : HasDerivAt u 0 z := hdz ▸ (hu1 z).hasDerivAt
      rw [hasDerivAt_iff_tendsto] at hu0
      have heq : (fun t : ℝ => ‖t - z‖⁻¹ * ‖|u t| - |u z| - (t - z) • (0 : ℝ)‖) =
          fun t : ℝ => ‖t - z‖⁻¹ * ‖u t - u z - (t - z) • (0 : ℝ)‖ := by
        ext t
        simp [h0]
      rw [heq]
      exact hu0
    refine ⟨hdiff1.differentiableAt, ?_⟩
    rcases lt_trichotomy (deriv (deriv u) z) 0 with hd2neg | hd2zero | hd2pos
    · have hu_le : ∀ᶠ t in 𝓝 z, u t ≤ 0 := by
        have hslope : Tendsto (fun t => deriv u t / (t - z)) (𝓝[≠] z)
            (𝓝 (deriv (deriv u) z)) := by
          have h : Tendsto (fun t => slope (deriv u) z t) (𝓝[≠] z)
              (𝓝 (deriv (deriv u) z)) := (hud z).hasDerivAt.tendsto_slope
          simpa only [slope_def_field, hdz, sub_zero] using h
        obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhdsWithin_iff.mp
          (hslope.eventually (eventually_lt_nhds hd2neg))
        rw [Metric.eventually_nhds_iff]
        refine ⟨δ, hδ, fun t ht => ?_⟩
        rcases lt_trichotomy t z with htz | rfl | hzt
        · have hmvt := exists_hasDerivAt_eq_slope u (deriv u) htz hu.continuous.continuousOn
            (fun w _ => (hu1 w).hasDerivAt)
          obtain ⟨c, hcw, hceq⟩ := hmvt
          have hc_dist : dist c z < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hcw.2)]
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htz)] at ht
            linarith [hcw.1]
          have hcd : deriv u c / (c - z) < 0 := hδ_lt ⟨hc_dist, hcw.2.ne⟩
          have hc_pos : 0 < deriv u c := by
            have := mul_pos_of_neg_of_neg hcd (sub_neg.mpr hcw.2)
            rwa [div_mul_cancel₀ _ (sub_neg.mpr hcw.2).ne] at this
          have hdiff_pos : 0 < (u z - u t) / (z - t) := hceq ▸ hc_pos
          have hut_neg : u z - u t > 0 := by
            have := mul_pos hdiff_pos (sub_pos.mpr htz)
            rwa [div_mul_cancel₀ _ (sub_pos.mpr htz).ne'] at this
          linarith
        · exact h0.le
        · have hmvt := exists_hasDerivAt_eq_slope u (deriv u) hzt hu.continuous.continuousOn
            (fun w _ => (hu1 w).hasDerivAt)
          obtain ⟨c, hcw, hceq⟩ := hmvt
          have hc_dist : dist c z < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hcw.1)]
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hzt)] at ht
            linarith [hcw.2]
          have hcd : deriv u c / (c - z) < 0 := hδ_lt ⟨hc_dist, hcw.1.ne'⟩
          have hc_neg : deriv u c < 0 := by
            have := mul_neg_of_neg_of_pos hcd (sub_pos.mpr hcw.1)
            rwa [div_mul_cancel₀ _ (sub_pos.mpr hcw.1).ne'] at this
          have hdiff_neg : (u t - u z) / (t - z) < 0 := hceq ▸ hc_neg
          have hut_neg : u t - u z < 0 := by
            have := mul_neg_of_neg_of_pos hdiff_neg (sub_pos.mpr hzt)
            rwa [div_mul_cancel₀ _ (sub_pos.mpr hzt).ne'] at this
          linarith
      have hev : (fun t => |u t|) =ᶠ[𝓝 z] (fun t => -u t) := by
        filter_upwards [hu_le] with t ht
        exact abs_of_nonpos ht
      have hev_d : deriv (fun t => |u t|) =ᶠ[𝓝 z] (fun t => -deriv u t) := by
        filter_upwards [hev.eventuallyEq_nhds] with t ht
        rw [ht.deriv_eq, deriv.fun_neg]
      exact (hud z).neg.congr_of_eventuallyEq hev_d
    · have hd2_zero : HasDerivAt (deriv (fun t => |u t|)) 0 z := by
        rw [hasDerivAt_iff_tendsto]
        have hud0 : HasDerivAt (deriv u) 0 z := hd2zero ▸ (hud z).hasDerivAt
        rw [hasDerivAt_iff_tendsto] at hud0
        refine squeeze_zero_norm ?_ hud0
        intro t
        simp only [hdiff1.deriv, hdz, sub_zero, smul_zero, Real.norm_eq_abs]
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (abs_deriv_le_deriv hu1 t) (inv_nonneg.mpr (abs_nonneg _))
      exact hd2_zero.differentiableAt
    · have hu_ge : ∀ᶠ t in 𝓝 z, 0 ≤ u t := by
        have hslope : Tendsto (fun t => deriv u t / (t - z)) (𝓝[≠] z)
            (𝓝 (deriv (deriv u) z)) := by
          have h : Tendsto (fun t => slope (deriv u) z t) (𝓝[≠] z)
              (𝓝 (deriv (deriv u) z)) := (hud z).hasDerivAt.tendsto_slope
          simpa only [slope_def_field, hdz, sub_zero] using h
        obtain ⟨δ, hδ, hδ_gt⟩ := Metric.mem_nhdsWithin_iff.mp
          (hslope.eventually (eventually_gt_nhds hd2pos))
        rw [Metric.eventually_nhds_iff]
        refine ⟨δ, hδ, fun t ht => ?_⟩
        rcases lt_trichotomy t z with htz | rfl | hzt
        · have hmvt := exists_hasDerivAt_eq_slope u (deriv u) htz hu.continuous.continuousOn
            (fun w _ => (hu1 w).hasDerivAt)
          obtain ⟨c, hcw, hceq⟩ := hmvt
          have hc_dist : dist c z < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hcw.2)]
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htz)] at ht
            linarith [hcw.1]
          have hcd : 0 < deriv u c / (c - z) := hδ_gt ⟨hc_dist, hcw.2.ne⟩
          have hc_neg : deriv u c < 0 := by
            have := mul_neg_of_pos_of_neg hcd (sub_neg.mpr hcw.2)
            rwa [div_mul_cancel₀ _ (sub_neg.mpr hcw.2).ne] at this
          have hdiff_neg : (u z - u t) / (z - t) < 0 := hceq ▸ hc_neg
          have hut_pos : u z - u t < 0 := by
            have := mul_neg_of_neg_of_pos hdiff_neg (sub_pos.mpr htz)
            rwa [div_mul_cancel₀ _ (sub_pos.mpr htz).ne'] at this
          linarith
        · exact h0.ge
        · have hmvt := exists_hasDerivAt_eq_slope u (deriv u) hzt hu.continuous.continuousOn
            (fun w _ => (hu1 w).hasDerivAt)
          obtain ⟨c, hcw, hceq⟩ := hmvt
          have hc_dist : dist c z < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hcw.1)]
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hzt)] at ht
            linarith [hcw.2]
          have hcd : 0 < deriv u c / (c - z) := hδ_gt ⟨hc_dist, hcw.1.ne'⟩
          have hc_pos : 0 < deriv u c := by
            have := mul_pos hcd (sub_pos.mpr hcw.1)
            rwa [div_mul_cancel₀ _ (sub_pos.mpr hcw.1).ne'] at this
          have hdiff_pos : 0 < (u t - u z) / (t - z) := hceq ▸ hc_pos
          have hut_pos : 0 < u t - u z := by
            have := mul_pos hdiff_pos (sub_pos.mpr hzt)
            rwa [div_mul_cancel₀ _ (sub_pos.mpr hzt).ne'] at this
          linarith
      have hev : (fun t => |u t|) =ᶠ[𝓝 z] u := by
        filter_upwards [hu_ge] with t ht
        exact abs_of_nonneg ht
      have hev_d : deriv (fun t => |u t|) =ᶠ[𝓝 z] deriv u := by
        filter_upwards [hev.eventuallyEq_nhds] with t ht
        exact ht.deriv_eq
      exact (hud z).congr_of_eventuallyEq hev_d
  · have hev : (fun t => |u t|) =ᶠ[𝓝 z] u := by
      filter_upwards [hu.continuous.continuousAt.eventually (eventually_gt_nhds hpos)] with t ht
      exact abs_of_pos ht
    have hev_d : deriv (fun t => |u t|) =ᶠ[𝓝 z] deriv u := by
      filter_upwards [hev.eventuallyEq_nhds] with t ht
      exact ht.deriv_eq
    exact ⟨(hu1 z).congr_of_eventuallyEq hev, (hud z).congr_of_eventuallyEq hev_d⟩

private lemma isolated_zeros_countable {u : ℝ → ℝ} (hu : Differentiable ℝ u) :
    {z : ℝ | u z = 0 ∧ deriv u z ≠ 0}.Countable := by
  let S : Set ℝ := {z : ℝ | u z = 0 ∧ deriv u z ≠ 0}
  have hiso : ∀ z ∈ S, ∃ q : ℚ × ℚ, (q.1 : ℝ) < z ∧ z < (q.2 : ℝ) ∧
      ∀ w ∈ S, (q.1 : ℝ) < w → w < (q.2 : ℝ) → w = z := by
    intro z ⟨hz0, hzd⟩
    have hslope : Tendsto (fun w => u w / (w - z)) (𝓝[≠] z) (𝓝 (deriv u z)) := by
      have h : Tendsto (fun w => slope u z w) (𝓝[≠] z) (𝓝 (deriv u z)) :=
        (hu z).hasDerivAt.tendsto_slope
      simpa only [slope_def_field, hz0, sub_zero] using h
    obtain ⟨δ, hδ, hδ_ne⟩ := Metric.mem_nhdsWithin_iff.mp
      (hslope.eventually_ne hzd)
    obtain ⟨q₁, hq₁1, hq₁2⟩ := exists_rat_btwn (show z - δ < z by linarith)
    obtain ⟨q₂, hq₂1, hq₂2⟩ := exists_rat_btwn (show z < z + δ by linarith)
    refine ⟨(q₁, q₂), hq₁2, hq₂1, fun w ⟨hw0, _⟩ hw1 hw2 => ?_⟩
    by_contra hwz
    have hdist : dist w z < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hne0 := hδ_ne ⟨hdist, hwz⟩
    simp [hw0] at hne0
  choose f hf using fun z : S => hiso z.1 z.2
  have hinj : Function.Injective f := by
    intro z₁ z₂ heq
    have h1 := hf z₁
    have h2 := hf z₂
    rw [heq] at h1
    exact Subtype.ext (h2.2.2 z₁.1 z₁.2 h1.1 h1.2.1)
  have hcnt : Countable S := hinj.countable
  exact Set.countable_coe_iff.mp hcnt

end OMA.S_mo_330682_proof

theorem OMA.solution : type_of% @OMA.S_mo_330682.main := by
  intro n f hf hfpos _ _ x a c hc
  dsimp only
  let s : (Fin n → ℝ) → ℝ → ℝ := fun y z =>
    Real.log (f (x + c * z)) - Real.log (f x) + ∑ i, (Real.log (f (y i)) - Real.log (f (a i)))
  let u : (Fin n → ℝ) → ℝ → ℝ := fun y z => Real.exp (s y z) - 1
  let logf : ℝ → ℝ := fun t => Real.log (f t)
  have hlogf_c3 : ContDiff ℝ 3 logf := hf.log (fun t => (hfpos t).ne')
  have hlogf_diff : Differentiable ℝ logf := hlogf_c3.differentiable (by norm_num)
  let u' : (Fin n → ℝ) → ℝ → ℝ := fun y z => Real.exp (s y z) * (c * deriv logf (x + c * z))
  have hu_deriv : ∀ y z, HasDerivAt (u y) (u' y z) z := by
    intro y z
    have hlin : HasDerivAt (fun t : ℝ => x + c * t) c z := by
      simpa using ((hasDerivAt_id z).const_mul c).const_add x
    have hs_deriv : HasDerivAt (s y) (c * deriv logf (x + c * z)) z := by
      have hcomp : HasDerivAt (fun t => logf (x + c * t)) (deriv logf (x + c * z) * c) z := by
        change HasDerivAt (logf ∘ fun t : ℝ => x + c * t) _ z
        exact (hlogf_diff (x + c * z)).hasDerivAt.comp z hlin
      simpa [s, mul_comm] using
        (hcomp.sub_const (Real.log (f x))).add_const (∑ i, (Real.log (f (y i)) - Real.log (f (a i))))
    simpa [u, u', mul_comm] using hs_deriv.exp.sub_const 1
  have hu_deriv_eq : ∀ y z, deriv (u y) z = u' y z := fun y z => (hu_deriv y z).deriv
  let N : Set (ℝ × (Fin n → ℝ)) := {p | u p.2 p.1 = 0 ∧ u' p.2 p.1 ≠ 0}
  have hs_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => s p.2 p.1) := by
    refine (((hlogf_c3.continuous.comp (continuous_const.add
      (continuous_const.mul continuous_fst))).sub continuous_const).add
      (continuous_finsetSum _ fun i _ =>
        ((hlogf_c3.continuous.comp ((continuous_apply i).comp continuous_snd)).sub
          continuous_const)))
  have hu_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => u p.2 p.1) :=
    (Real.continuous_exp.comp hs_cont).sub continuous_const
  have hderiv_logf_cont : Continuous (deriv logf) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp
      (show ContDiff ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) logf from hlogf_c3)).2.2.continuous
  have hu'_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => u' p.2 p.1) :=
    (Real.continuous_exp.comp hs_cont).mul (continuous_const.mul
      (hderiv_logf_cont.comp (continuous_const.add (continuous_const.mul continuous_fst))))
  have hN_meas : MeasurableSet N :=
    (isClosed_eq hu_cont continuous_const).measurableSet.inter
      ((isClosed_eq hu'_cont continuous_const).isOpen_compl.measurableSet)
  refine ⟨N, hN_meas, ?_, ?_⟩
  · rw [MeasureTheory.Measure.prod_apply_symm hN_meas]
    have hsec : ∀ y : Fin n → ℝ,
        MeasureTheory.volume ((fun z : ℝ => (z, y)) ⁻¹' N) = 0 := by
      intro y
      have heq : (fun z : ℝ => (z, y)) ⁻¹' N = {z : ℝ | u y z = 0 ∧ deriv (u y) z ≠ 0} := by
        ext z
        simp [N, hu_deriv_eq]
      rw [heq]
      have hu_y_diff : Differentiable ℝ (u y) := fun z => (hu_deriv y z).differentiableAt
      exact (OMA.S_mo_330682_proof.isolated_zeros_countable hu_y_diff).measure_zero _
    simp only [hsec, MeasureTheory.lintegral_zero]
  · intro p hp
    have hpz : u p.2 p.1 = 0 → deriv (u p.2) p.1 = 0 := by
      intro hu0
      rw [hu_deriv_eq]
      by_contra hne
      exact hp ⟨hu0, hne⟩
    have hu_c2 : ContDiff ℝ 2 (u p.2) := by
      have hlin : ContDiff ℝ 3 (fun t : ℝ => x + c * t) :=
        contDiff_const.add (contDiff_const.mul contDiff_id)
      have hs_c3 : ContDiff ℝ 3 (s p.2) :=
        ((hlogf_c3.comp hlin).sub contDiff_const).add contDiff_const
      have hu_c3 : ContDiff ℝ 3 (u p.2) := hs_c3.exp.sub contDiff_const
      exact hu_c3.of_le (by norm_num)
    simpa [u, s] using OMA.S_mo_330682_proof.abs_twice_diff hu_c2 hpz
