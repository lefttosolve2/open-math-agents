import OMAStatements.S_mo_496236

open Set Filter Function Topology ENNReal
open scoped Manifold NNReal

namespace OMA.X_mo_496236

open OMA.S_mo_496236

abbrev Line := EuclideanSpace ℝ (Fin 1)

noncomputable def coord : Line ≃ₜ ℝ :=
  (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph

lemma cube_mono : StrictMono (fun x : ℝ => x^3) :=
  Odd.strictMono_pow (by decide)

lemma cube_surj : Surjective (fun x : ℝ => x^3) := by
  intro z
  let B := |z|+1
  have hB : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg z]
  have hB' : B ≤ B^3 := by
    have h := pow_le_pow_left₀ (show 0 ≤ (1 : ℝ) by norm_num) hB 2
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ B by linarith)]
  have hab : -B ≤ B := by linarith
  have hw : z ∈ Icc ((-B)^3) (B^3) := by
    have hz := abs_le.mp (show |z| ≤ B by dsimp [B]; linarith)
    constructor
    · rw [show (-B)^3 = -(B^3) by ring]
      linarith [hz.1]
    · linarith [hz.2]
  have hc : ContinuousOn (fun x : ℝ => x^3) (Icc (-B) B) := by fun_prop
  obtain ⟨x, _, he⟩ := intermediate_value_Icc hab hc hw
  exact ⟨x, he⟩

noncomputable def cube : ℝ ≃ₜ ℝ :=
  (OrderIso.ofSurjective (OrderEmbedding.ofStrictMono _ cube_mono) cube_surj).toHomeomorph

@[simp] lemma cube_apply (x : ℝ) : cube x = x^3 := rfl

noncomputable abbrev pullMetric (e : Line ≃ₜ ℝ) : MetricSpace Line :=
  MetricSpace.induced e e.injective inferInstance

lemma pull_compatible (e : Line ≃ₜ ℝ) : CompatComplete inferInstance (pullMetric e) := by
  refine ⟨e.isInducing.eq_induced.symm, ?_⟩
  let : UniformSpace Line := (pullMetric e).toPseudoMetricSpace.toUniformSpace
  have h : IsUniformInducing (e : Line → ℝ) := ⟨rfl⟩
  exact h.completeSpace_congr e.surjective |>.mpr inferInstance

lemma pull_length (e : Line ≃ₜ ℝ) (γ : ℝ → Line) (a b : ℝ) :
    clen (pullMetric e) γ a b = eVariationOn (e ∘ γ) (Icc a b) := rfl

lemma variation_edist_of_mono {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hmono : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) :
    eVariationOn f (Icc a b) = edist (f a) (f b) := by
  rw [edist_dist, Real.dist_eq]
  rcases hmono with hm | hm
  · have he := eVariationOn.comp_eq_of_monotoneOn id f hm
    rw [hcont.image_Icc_of_monotoneOn hab hm, eVariationOn_id_Icc] at he
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab))]
    exact he
  · have he := eVariationOn.comp_eq_of_antitoneOn id f hm
    rw [hcont.image_Icc_of_antitoneOn hab hm, eVariationOn_id_Icc] at he
    rw [abs_of_nonneg (sub_nonneg.mpr (hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab))]
    exact he

lemma d_from_rect_paths (e : Line ≃ₜ ℝ) (hm : Monotone (e ∘ coord.symm)) (x y : Line) :
    ENNReal.ofReal (@dist Line (pullMetric e).toPseudoMetricSpace.toDist x y) =
      pathDist inferInstance (pullMetric coord) (clen (pullMetric e)) x y := by
  change ENNReal.ofReal (dist (e x) (e y)) = _
  rw [← edist_dist]
  apply le_antisymm
  · simp only [pathDist, le_iInf_iff]
    rintro γ a b ⟨hr, rfl, rfl⟩
    rw [pull_length]
    exact eVariationOn.edist_le _ ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩
  · let v : ℝ → ℝ := fun t => coord x + t * (coord y - coord x)
    let γ : ℝ → Line := coord.symm ∘ v
    have hcont : Continuous v := by dsimp [v]; fun_prop
    have hc : Continuous γ := coord.symm.continuous.comp hcont
    have he : coord ∘ γ = v := by ext t; simp [γ]
    have h01 : (0 : ℝ) ≤ 1 := by norm_num
    have hmono : Monotone v ∨ Antitone v := by
      rcases le_total (coord x) (coord y) with h | h
      · exact Or.inl (fun a b hab => add_le_add_right
          (mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr h)) (coord x))
      · exact Or.inr (fun a b hab => add_le_add_right
          (mul_le_mul_of_nonpos_right hab (sub_nonpos.mpr h)) (coord x))
    have hr : Rect inferInstance (pullMetric coord) γ 0 1 := by
      refine ⟨h01, hc.continuousOn, ?_⟩
      rw [pull_length, he, variation_edist_of_mono h01 hcont.continuousOn]
      · exact edist_ne_top _ _
      · exact hmono.imp (fun h => h.monotoneOn _) (fun h => h.antitoneOn _)
    have hx : γ 0 = x := by simp [γ, v]
    have hy : γ 1 = y := by simp [γ, v]
    calc pathDist inferInstance (pullMetric coord) (clen (pullMetric e)) x y
        ≤ clen (pullMetric e) γ 0 1 :=
          iInf_le_of_le γ (iInf_le_of_le 0 (iInf_le_of_le 1 (iInf_le _ ⟨hr, hx, hy⟩)))
      _ = edist (e x) (e y) := by
        rw [pull_length, variation_edist_of_mono h01 (e.continuous.comp hc).continuousOn]
        · simp [hx, hy]
        · change MonotoneOn ((e ∘ coord.symm) ∘ v) _ ∨ AntitoneOn ((e ∘ coord.symm) ∘ v) _
          exact hmono.imp (fun h => (hm.comp h).monotoneOn _) (fun h => (hm.comp_antitone h).antitoneOn _)

lemma cube_comp_bv {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (h : BoundedVariationOn f (Icc a b)) : BoundedVariationOn (cube ∘ f) (Icc a b) := by
  let B := max 0 (sSup ((fun x : ℝ => |x|) '' (f '' Icc a b)))
  have hb : 0 ≤ B := le_max_left _ _
  have hbd : MapsTo f (Icc a b) (Icc (-B) B) := by
    intro x hx
    apply abs_le.mp
    have hK : IsCompact ((fun x : ℝ => |x|) '' (f '' Icc a b)) :=
      (isCompact_Icc.image_of_continuousOn hc).image continuous_abs
    exact (le_csSup hK.bddAbove ⟨f x, ⟨x,hx,rfl⟩, rfl⟩).trans (le_max_right _ _)
  have hl : LipschitzOnWith ⟨3*B^2, by positivity⟩ cube (Icc (-B) B) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_deriv_le
    · intro x _
      simpa only [show (cube : ℝ → ℝ) = fun x => x^3 from rfl] using
        (hasDerivAt_pow 3 x).differentiableAt
    · intro x hx
      change ‖deriv (fun y : ℝ => y^3) x‖ ≤ 3*B^2
      rw [(hasDerivAt_pow 3 x).deriv]
      have hx' : |x| ≤ B := abs_le.mpr hx
      norm_num
      have hs := pow_le_pow_left₀ (abs_nonneg x) hx' 2
      rw [sq_abs] at hs
      linarith
  exact hl.comp_boundedVariationOn hbd h

lemma variation_add (f : ℝ → ℝ) {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b) :
    eVariationOn f (Icc a s) + eVariationOn f (Icc s b) = eVariationOn f (Icc a b) := by
  simpa using eVariationOn.Icc_add_Icc f (s := univ) has hsb (mem_univ s)

lemma continuous_accumulated_variation {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b)) (hbv : BoundedVariationOn f (Icc a b)) :
    ContinuousOn (fun y => eVariationOn f (Icc a y)) (Icc a b) := by
  intro s hs
  let J := Icc a b
  let l (y : ℝ) := eVariationOn f (J ∩ Icc y s)
  let r (y : ℝ) := eVariationOn f (J ∩ Icc s y)
  let v (y : ℝ) := eVariationOn f (Icc a y)
  have hlf : Tendsto l (𝓝[J] s) (𝓝 0) :=
    hbv.tendsto_eVariationOn_Icc_zero_left ((hc s hs).mono inter_subset_left)
  have hrf : Tendsto r (𝓝[J] s) (𝓝 0) :=
    hbv.tendsto_eVariationOn_Icc_zero_right s ((hc s hs).mono inter_subset_left)
  have hcut : J = (J ∩ Iic s) ∪ (J ∩ Ici s) := by
    ext y
    simpa [and_or_left] using (show y ∈ J ↔ y ∈ J ∧ (y ≤ s ∨ s ≤ y) from by simp [le_total])
  change Tendsto v (𝓝[J] s) (𝓝 (v s))
  nth_rewrite 1 [hcut]
  rw [nhdsWithin_union, tendsto_sup]
  constructor
  · have h : Tendsto (fun y => v s - l y) (𝓝[J ∩ Iic s] s) (𝓝 (v s - 0)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds (hlf.mono_left (nhdsWithin_mono _ inter_subset_left))
        (Or.inr zero_ne_top)
    rw [tsub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have he : l y = eVariationOn f (Icc y s) := by
      dsimp [l]
      rw [inter_eq_right.mpr (Icc_subset_Icc hy.1.1 hs.2)]
    have htop : l y ≠ ⊤ := hbv.mono inter_subset_left
    rw [he] at htop
    dsimp [v]
    rw [he, ← variation_add f hy.1.1 hy.2, ENNReal.add_sub_cancel_right htop]
  · have h : Tendsto (fun y => v s + r y) (𝓝[J ∩ Ici s] s) (𝓝 (v s + 0)) :=
      tendsto_const_nhds.add (hrf.mono_left (nhdsWithin_mono _ inter_subset_left))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have he : r y = eVariationOn f (Icc s y) := by
      dsimp [r]
      rw [inter_eq_right.mpr (Icc_subset_Icc hs.1 hy.1.2)]
    rw [he]
    exact variation_add f hs.1 hy.2

noncomputable def warped : Line ≃ₜ ℝ := coord.trans cube

lemma length_structure :
    IsLengthStructure inferInstance (pullMetric coord) (clen (pullMetric warped)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro γ γ' a b he
    rw [pull_length, pull_length]
    exact eVariationOn.congr (fun t ht => congrArg warped (he ht))
  · intro γ a b c _ hc
    simp only [pull_length]
    exact (variation_add _ hc.1 hc.2).symm
  · intro γ a b hg
    simp only [pull_length]
    apply continuous_accumulated_variation (warped.continuous.comp_continuousOn hg.2.1)
    have hb : BoundedVariationOn (coord ∘ γ) (Icc a b) := hg.2.2
    exact cube_comp_bv (coord.continuous.comp_continuousOn hg.2.1) hb
  · intro γ a b φ a' b' _ hab hc he
    rw [pull_length, pull_length]
    change eVariationOn ((warped ∘ γ) ∘ φ) (Icc a' b') = _
    rcases he with ⟨hm, h0, h1⟩ | ⟨hm, h0, h1⟩
    · rw [eVariationOn.comp_eq_of_monotoneOn _ _ hm.monotoneOn,
        hc.image_Icc_of_monotoneOn hab hm.monotoneOn, h0, h1]
    · rw [eVariationOn.comp_eq_of_antitoneOn _ _ hm.antitoneOn,
        hc.image_Icc_of_antitoneOn hab hm.antitoneOn, h0, h1]
  · intro x U hU
    have hV : warped.symm ⁻¹' U ∈ 𝓝 (warped x) := by
      apply warped.symm.continuous.continuousAt
      simpa using hU
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨ENNReal.ofReal r, ENNReal.ofReal_pos.mpr hr, ?_⟩
    intro γ a b hg hx hy
    have hlen := eVariationOn.edist_le (warped ∘ γ) (s := Icc a b)
      (x := a) (y := b) ⟨le_rfl, hg.1⟩ ⟨hg.1, le_rfl⟩
    rw [pull_length]
    apply le_trans _ hlen
    rw [edist_dist, Function.comp_apply, Function.comp_apply, hx, dist_comm]
    apply ENNReal.ofReal_mono
    by_contra! ht
    exact hy (by simpa using hsub ht)

noncomputable def oscillating (x : ℝ) : ℝ := x * Real.cos (Real.pi / x)

lemma oscillating_zero : oscillating 0 = 0 := by simp [oscillating]

lemma oscillating_continuous : Continuous oscillating := by
  apply continuous_iff_continuousAt.2
  intro x
  by_cases hx : x = 0
  · subst x
    change Tendsto oscillating (𝓝 0) (𝓝 (oscillating 0))
    rw [oscillating_zero, tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa using (continuous_abs.tendsto (0 : ℝ)))
    intro x
    rw [Real.norm_eq_abs, oscillating, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · unfold oscillating
    exact continuousAt_id.mul (Real.continuous_cos.continuousAt.comp
      (continuousAt_const.div continuousAt_id hx))

noncomputable def timeAt (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)

lemma timeAt_pos (n : ℕ) : 0 < timeAt n := by unfold timeAt; positivity

lemma timeAt_bounds (n : ℕ) : timeAt n ∈ Icc (0 : ℝ) 1 := by
  refine ⟨(timeAt_pos n).le, ?_⟩
  unfold timeAt
  exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])

lemma timeAt_anti : Antitone timeAt := by
  intro i j hij
  unfold timeAt
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

lemma oscillating_at (n : ℕ) : oscillating (timeAt n) = timeAt n * (-1)^ (n+1) := by
  unfold oscillating
  congr 1
  rw [show Real.pi / timeAt n = ((n+1 : ℕ) : ℝ) * Real.pi by
    unfold timeAt
    push_cast
    field_simp]
  exact Real.cos_nat_mul_pi (n+1)

lemma edist_oscillating_ge (n : ℕ) :
    ENNReal.ofReal (timeAt n) ≤ edist (oscillating (timeAt (n+1))) (oscillating (timeAt n)) := by
  rw [edist_dist, Real.dist_eq, oscillating_at, oscillating_at, pow_succ (-1 : ℝ) (n+1)]
  rw [show timeAt (n+1) * ((-1)^(n+1) * (-1)) - timeAt n * (-1)^(n+1) =
      -(timeAt (n+1) + timeAt n) * (-1)^(n+1) by ring]
  rw [abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_nonneg (add_nonneg (timeAt_pos (n+1)).le (timeAt_pos n).le)]
  exact ENNReal.ofReal_mono (le_add_of_nonneg_left (timeAt_pos (n+1)).le)

lemma oscillating_unbounded : ¬ BoundedVariationOn oscillating (Icc (0 : ℝ) 1) := by
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).1
  push_cast
  change Summable timeAt
  apply summable_of_sum_range_le
    (c := (eVariationOn oscillating (Icc (0 : ℝ) 1)).toReal) (fun n => (timeAt_pos n).le)
  intro n
  rw [← ENNReal.ofReal_le_iff_le_toReal h, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => (timeAt_pos i).le)]
  have hm : Monotone (fun i : ℕ => (OrderDual.toDual (timeAt i))) := timeAt_anti
  have hle := eVariationOn.sum_le (n := n) (f := oscillating ∘ OrderDual.ofDual)
    (s := OrderDual.ofDual ⁻¹' Icc (0 : ℝ) 1) hm timeAt_bounds
  rw [eVariationOn.comp_ofDual] at hle
  exact (Finset.sum_le_sum (fun i _ => edist_oscillating_ge i)).trans hle

noncomputable def cubeOsc (x : ℝ) := (oscillating x)^3

lemma cubeOsc_formula (x : ℝ) : cubeOsc x = x^3 * (Real.cos (Real.pi/x))^3 := by
  simp only [cubeOsc, oscillating, mul_pow]

lemma cubeOsc_deriv_zero : HasDerivAt cubeOsc 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun x : ℝ => x^2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (fun x : ℝ => x^2) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  rw [slope_fun_def_field]
  change ‖(cubeOsc x - cubeOsc 0) / (x - 0)‖ ≤ x^2
  rw [cubeOsc_formula, show cubeOsc 0 = 0 by simp [cubeOsc, oscillating_zero], sub_zero, sub_zero]
  rw [show x^3 * Real.cos (Real.pi/x)^3 / x = x^2 * Real.cos (Real.pi/x)^3 by
    field_simp]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg x), abs_pow]
  exact mul_le_of_le_one_right (sq_nonneg x)
    (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))

lemma cubeOsc_deriv (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt cubeOsc
      (3*x^2*Real.cos (Real.pi/x)^3 +
       3*Real.pi*x*Real.cos (Real.pi/x)^2*Real.sin (Real.pi/x)) x := by
  have h₁ : HasDerivAt (fun t : ℝ => Real.pi / t) (-(Real.pi / x^2)) x := by
    simpa [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv hx).const_mul Real.pi
  have h₂ := ((Real.hasDerivAt_cos (Real.pi/x)).comp x h₁).pow 3
  have he : (fun t : ℝ => t^3 * (Real.cos ∘ (fun z : ℝ => Real.pi/z)) t ^ 3) = cubeOsc :=
    funext fun t => (cubeOsc_formula t).symm
  have h₃ := (hasDerivAt_pow 3 x).mul h₂
  change HasDerivAt (fun t => t^3 * (Real.cos ∘ (fun z : ℝ => Real.pi/z)) t ^ 3) _ _ at h₃
  rw [he] at h₃
  convert h₃ using 1
  simp only [Function.comp_apply]
  norm_num
  field_simp
  <;> ring

lemma cubeOsc_lip :
    LipschitzOnWith ⟨3+3*Real.pi, by positivity⟩ cubeOsc (Icc (0 : ℝ) 1) := by
  apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_deriv_le
  · intro x _
    by_cases hx : x = 0
    · subst x
      exact cubeOsc_deriv_zero.differentiableAt
    · exact (cubeOsc_deriv x hx).differentiableAt
  · intro x hx
    change ‖deriv cubeOsc x‖ ≤ 3+3*Real.pi
    by_cases h : x = 0
    · subst x
      rw [cubeOsc_deriv_zero.deriv, norm_zero]
      positivity
    · rw [(cubeOsc_deriv x h).deriv]
      have hx₀ : 0 ≤ x := hx.1
      let c := Real.cos (Real.pi/x)
      let s := Real.sin (Real.pi/x)
      have hc := Real.abs_cos_le_one (Real.pi/x)
      have hr := Real.abs_sin_le_one (Real.pi/x)
      change ‖3*x^2*c^3 + 3*Real.pi*x*c^2*s‖ ≤ _
      calc
        _ ≤ ‖3*x^2*c^3‖ + ‖3*Real.pi*x*c^2*s‖ := norm_add_le _ _
        _ ≤ 3 + 3*Real.pi := by
          simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1,
            abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (by norm_num : 0 ≤ (3 : ℝ))]
          have hx₂ : x^2 ≤ 1 := pow_le_one₀ hx.1 hx.2
          have hc₂ : |c|^2 ≤ 1 := pow_le_one₀ (abs_nonneg c) hc
          have hc₃ : |c|^3 ≤ 1 := pow_le_one₀ (abs_nonneg c) hc
          apply add_le_add
          · calc
              _ ≤ 3*x^2 := mul_le_of_le_one_right (by positivity) hc₃
              _ ≤ 3 := by linarith
          · calc
              _ ≤ 3*Real.pi*x*|c|^2 := mul_le_of_le_one_right (by positivity) hr
              _ ≤ 3*Real.pi*x := mul_le_of_le_one_right (by positivity) hc₂
              _ ≤ 3*Real.pi := mul_le_of_le_one_right (by positivity) hx.2

lemma curve_exists : ∃ γ : ℝ → Line,
    Rect inferInstance (pullMetric warped) γ 0 1 ∧ ¬ Rect inferInstance (pullMetric coord) γ 0 1 := by
  let γ := coord.symm ∘ oscillating
  have hγ : ContinuousOn γ (Icc (0 : ℝ) 1) :=
    (coord.symm.continuous.comp oscillating_continuous).continuousOn
  have h₁ : coord ∘ γ = oscillating := by ext t; simp [γ]
  have h₂ : warped ∘ γ = cubeOsc := by ext t; simp [γ, warped, cubeOsc]
  refine ⟨γ, ⟨zero_le_one, hγ, ?_⟩, ?_⟩
  · rw [pull_length, h₂]
    exact cubeOsc_lip.comp_boundedVariationOn (mapsTo_id _) (BoundedVariationOn.id_Icc 0 1)
  · intro h
    apply oscillating_unbounded
    simpa only [BoundedVariationOn, pull_length, h₁] using h.2.2

theorem witness : type_of% @OMA.S_mo_496236.main := by
  refine ⟨1, Line, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    pullMetric coord, pullMetric warped, clen (pullMetric warped), pull_compatible coord,
    ?_, length_structure, ?_, pull_compatible warped, curve_exists⟩
  · exact d_from_rect_paths coord (by intro x y h; simpa using h)
  · exact d_from_rect_paths warped (by intro x y h; simpa [warped] using cube_mono.monotone h)

end OMA.X_mo_496236

theorem OMA.solution : type_of% @OMA.S_mo_496236.main :=
  OMA.X_mo_496236.witness
