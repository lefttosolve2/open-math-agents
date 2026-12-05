import OMAStatements.S_arxiv_2505_02480

/-!
Write a smooth Dirichlet input as δa, where δ is the inward distance in
the collar. Replace δ by εψ(δ/ε), using the nonresonant solution ψ.
The second normal derivative of this profile cancels the singular
potential exactly. Its values tend to δ and its first derivatives tend
to one inside the domain, with uniform bounds on the compact closure.
Dominated convergence gives approximation in the graph norm. The
resolvent bound then extends the graph approximation to strong
convergence on all inputs.
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology ContDiff ENNReal

open OMA.S_arxiv_2505_02480

noncomputable section

/-- Graph criterion for strong resolvent convergence of self-adjoint operators. -/
def GraphConverges {E : Type*} [MetricSpace E] (G : ℝ → Set E) (G₀ : Set E) : Prop :=
  ∀ q ∈ G₀, Tendsto (fun ε => Metric.infDist q (G ε)) (𝓝[>] 0) (𝓝 0)


private theorem partial_mul {d : ℕ} (i : Fin d) {u v : Ambient d → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    partialDeriv i (fun x => u x * v x) = fun x => partialDeriv i u x * v x + u x * partialDeriv i v x := by
  funext x
  unfold partialDeriv
  change (fderiv ℝ (u * v) x) _ = _
  rw [((hu x).hasFDerivAt.mul (hv x).hasFDerivAt).fderiv]
  simp [mul_comm, add_comm]

private theorem partial_add {d : ℕ} (i : Fin d) {u v : Ambient d → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    partialDeriv i (fun x => u x + v x) = fun x => partialDeriv i u x + partialDeriv i v x := by
  funext x
  unfold partialDeriv
  change (fderiv ℝ (u + v) x) _ = _
  rw [((hu x).hasFDerivAt.add (hv x).hasFDerivAt).fderiv]
  rfl

private theorem partial_comp {d : ℕ} (i : Fin d) {u : Ambient d → ℝ} {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hu : Differentiable ℝ u) :
    partialDeriv i (fun x => f (u x)) = fun x => deriv f (u x) * partialDeriv i u x := by
  funext x
  unfold partialDeriv
  change (fderiv ℝ (f ∘ u) x) _ = _
  rw [((hf (u x)).hasDerivAt.comp_hasFDerivAt x (hu x).hasFDerivAt).fderiv]
  rfl

private theorem smooth_partial {d : ℕ} (i : Fin d) {u : Ambient d → ℝ}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (partialDeriv i u) := by
  exact (hu.fderiv_right (show (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞) by simp)).clm_apply contDiff_const

private theorem smooth_lap {d : ℕ} {u : Ambient d → ℝ}
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (lap u) := by
  unfold lap
  exact ContDiff.sum (fun i _ => smooth_partial i (smooth_partial i hu))

private theorem partial_comp_mul_two {d : ℕ} (i : Fin d) {u v : Ambient d → ℝ} {f : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ f)
    (x : Ambient d) :
    partialDeriv i (partialDeriv i (fun x => f (u x) * v x)) x =
      f (u x) * partialDeriv i (partialDeriv i v) x +
      deriv f (u x) * (2 * (partialDeriv i u x * partialDeriv i v x) +
        partialDeriv i (partialDeriv i u) x * v x) +
      deriv (deriv f) (u x) * (partialDeriv i u x * partialDeriv i u x) * v x := by
  have hu' := hu.differentiable (by simp)
  have hv' := hv.differentiable (by simp)
  have hf' := hf.differentiable (by simp)
  have hf₁ : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hdu := (smooth_partial i hu).differentiable (by simp)
  have hdv := (smooth_partial i hv).differentiable (by simp)
  have hc : Differentiable ℝ (fun y => f (u y)) := hf'.comp hu'
  have hc₁ : Differentiable ℝ (fun y => deriv f (u y)) := (hf₁.differentiable (by simp)).comp hu'
  rw [partial_mul i hc hv', partial_comp i hf' hu']
  have hp : Differentiable ℝ (fun y => deriv f (u y) * partialDeriv i u y) := hc₁.mul hdu
  have hleft : Differentiable ℝ (fun y => (deriv f (u y) * partialDeriv i u y) * v y) :=
    hp.mul hv'
  have hright : Differentiable ℝ (fun y => f (u y) * partialDeriv i v y) := hc.mul hdv
  rw [partial_add i hleft hright]
  rw [partial_mul i hp hv', partial_mul i hc hdv, partial_mul i hc₁ hdu]
  rw [partial_comp i hf' hu', partial_comp i (hf₁.differentiable (by simp)) hu']
  ring

private theorem lap_comp_mul {d : ℕ} {u v : Ambient d → ℝ} {f : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ f) (x : Ambient d) :
    lap (fun y => f (u y) * v y) x =
      f (u x) * lap v x +
      deriv f (u x) * (2 * cross u v x + lap u x * v x) +
      deriv (deriv f) (u x) * cross u u x * v x := by
  simp only [lap, cross, partial_comp_mul_two _ hu hv hf, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]


private def profile (V : NonresonantPotential) (ε t : ℝ) : ℝ :=
  ε * V.solution (t / ε)

private theorem smooth_profile (V : NonresonantPotential) (ε : ℝ) :
    ContDiff ℝ ∞ (profile V ε) := by
  unfold profile
  exact contDiff_const.mul (V.smoothSolution.comp (contDiff_id.div_const ε))

private theorem profile_first (V : NonresonantPotential) {ε : ℝ} (he : ε ≠ 0) :
    deriv (profile V ε) = fun t => deriv V.solution (t / ε) := by
  funext t
  have hlin : HasDerivAt (fun x : ℝ => x / ε) (1 / ε) t := (hasDerivAt_id t).div_const ε
  have h := (((V.smoothSolution.differentiable (by simp) (t / ε)).hasDerivAt).comp t hlin).const_mul ε
  change HasDerivAt (profile V ε) _ t at h
  rw [h.deriv]
  field_simp

private theorem profile_second (V : NonresonantPotential) {ε : ℝ} (he : ε ≠ 0) (t : ℝ) :
    deriv (deriv (profile V ε)) t = deriv (deriv V.solution) (t / ε) / ε := by
  rw [profile_first V he]
  have hlin : HasDerivAt (fun x : ℝ => x / ε) (1 / ε) t := (hasDerivAt_id t).div_const ε
  have hs : ContDiff ℝ ∞ (deriv V.solution) :=
    ContDiff.deriv' (by simpa using V.smoothSolution)
  have h := ((hs.differentiable (by simp) (t / ε)).hasDerivAt.comp t hlin)
  change HasDerivAt (fun x => deriv V.solution (x / ε)) _ t at h
  rw [h.deriv]
  ring

private theorem solution_tail_deriv (V : NonresonantPotential) {t : ℝ} (ht : V.supportBound < t) :
    deriv V.solution t = 1 := by
  have h : V.solution =ᶠ[𝓝 t] (fun x => x + V.offset) :=
    Filter.Eventually.mono (Ioi_mem_nhds ht) fun x hx => V.affineTail x hx
  rw [h.deriv_eq]
  exact ((hasDerivAt_id t).add_const _).deriv

private theorem profile_cancels {d : ℕ} (D : SmoothDomain d) (V : NonresonantPotential)
    {ε : ℝ} (he : 0 < ε) (hw : ε * V.supportBound < D.collarWidth) {x : Ambient d}
    (hx : x ∈ D.carrier) :
    scaledPotential D V ε x * profile V ε (D.depth x) =
      deriv (deriv (profile V ε)) (D.depth x) * cross D.depth D.depth x := by
  rw [profile_second V he.ne', V.equation _ (div_pos (D.positiveDepth x hx) he)]
  unfold scaledPotential profile
  by_cases hc : min (D.depth x) (Metric.infDist x (frontier D.carrier)) < D.collarWidth
  · obtain ⟨hd, ht⟩ := D.collar x hx hc
    rw [← hd, ht]
    field_simp
  · have hlow := le_min_iff.mp (not_lt.mp hc)
    have hdepth : V.supportBound < D.depth x / ε := by
      rw [lt_div_iff₀ he]
      simpa [mul_comm] using hw.trans_le hlow.1
    have hdist : V.supportBound < Metric.infDist x (frontier D.carrier) / ε := by
      rw [lt_div_iff₀ he]
      simpa [mul_comm] using hw.trans_le hlow.2
    rw [V.zeroOutside _ hdepth, V.zeroOutside _ hdist]
    simp

private theorem lap_depth_mul {d : ℕ} {u v : Ambient d → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : Ambient d) :
    lap (fun y => u y * v y) x = u x * lap v x + 2 * cross u v x + lap u x * v x := by
  simpa [deriv_id'', deriv_const, add_assoc] using
    lap_comp_mul hu hv (f := id) contDiff_id x

private theorem layer_operator {d : ℕ} (D : SmoothDomain d) (V : NonresonantPotential)
    {ε : ℝ} (he : 0 < ε) (hw : ε * V.supportBound < D.collarWidth)
    {a : Ambient d → ℝ} (ha : ContDiff ℝ ∞ a) {x : Ambient d} (hx : x ∈ D.carrier) :
    -lap (fun y => profile V ε (D.depth y) * a y) x +
      scaledPotential D V ε x * (profile V ε (D.depth x) * a x) =
      -(profile V ε (D.depth x) * lap a x +
        deriv (profile V ε) (D.depth x) * (2 * cross D.depth a x + lap D.depth x * a x)) := by
  rw [lap_comp_mul D.smoothDepth ha (smooth_profile V ε)]
  rw [← mul_assoc, profile_cancels D V he hw hx]
  ring

private theorem bounded_on_halfline {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ} {b : ℝ}
    (htail : ∀ t > a, g t = b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ‖g t‖ ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := a)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max M ‖b‖, (norm_nonneg b).trans (le_max_right _ _), fun t ht => ?_⟩
  rcases le_or_gt t a with h | h
  · exact (hM t ⟨ht, h⟩).trans (le_max_left _ _)
  · rw [htail t h]
    exact le_max_right _ _

private theorem profile_bounds (V : NonresonantPotential) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ ε t, 0 < ε → 0 ≤ t →
      ‖profile V ε t - t‖ ≤ ε * B ∧ ‖deriv (profile V ε) t‖ ≤ C := by
  have hd : ContDiff ℝ ∞ (deriv V.solution) :=
    ContDiff.deriv' (by simpa using V.smoothSolution)
  obtain ⟨B, hB, hb⟩ := bounded_on_halfline
    (V.smoothSolution.continuous.sub continuous_id) (a := V.supportBound) (b := V.offset)
    (by intro t ht; change V.solution t - t = _; rw [V.affineTail t ht]; ring)
  obtain ⟨C, hC, hc⟩ := bounded_on_halfline hd.continuous (a := V.supportBound) (b := 1)
    (by intro t ht; exact solution_tail_deriv V ht)
  refine ⟨B, C, hB, hC, fun ε t he ht => ⟨?_, ?_⟩⟩
  · have h : profile V ε t - t = ε * (V.solution (t / ε) - t / ε) := by
      unfold profile
      field_simp
    rw [h, norm_mul, Real.norm_eq_abs, abs_of_pos he]
    exact mul_le_mul_of_nonneg_left (hb _ (div_nonneg ht he.le)) he.le
  · rw [profile_first V he.ne']
    exact hc _ (div_nonneg ht he.le)

private theorem profile_limit (V : NonresonantPotential) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε => profile V ε t) (𝓝[>] 0) (𝓝 t) ∧
      Tendsto (fun ε => deriv (profile V ε) t) (𝓝[>] 0) (𝓝 1) := by
  have ht' : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < t / V.supportBound := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (div_pos ht V.positiveBound))] with ε hp hq
    exact ⟨hp, hq⟩
  have htail {ε : ℝ} (he : 0 < ε) (hlt : ε < t / V.supportBound) :
      V.supportBound < t / ε := by
    rw [lt_div_iff₀ he, mul_comm]
    exact (lt_div_iff₀ V.positiveBound).mp hlt
  constructor
  · refine (tendsto_congr' (f₁ := fun ε : ℝ => t + ε * V.offset) ?_).mp ?_
    · filter_upwards [ht'] with ε ⟨he, hl⟩
      unfold profile
      rw [V.affineTail _ (htail he hl)]
      field_simp
    · have hlim : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (hlim.mul_const V.offset).const_add t
  · refine (tendsto_congr' (f₁ := fun _ : ℝ => (1 : ℝ)) ?_).mp tendsto_const_nhds
    filter_upwards [ht'] with ε ⟨he, hl⟩
    simpa only [profile_first V he.ne'] using (solution_tail_deriv V (htail he hl)).symm

private theorem finite_domain {d : ℕ} (D : SmoothDomain d) : IsFiniteMeasure D.measure := by
  apply isFiniteMeasure_restrict.mpr
  exact ne_top_of_le_ne_top D.compactClosure.measure_lt_top.ne (measure_mono subset_closure)

private theorem domain_almostEverywhere {d : ℕ} (D : SmoothDomain d) :
    ∀ᵐ x ∂D.measure, x ∈ D.carrier :=
  ae_restrict_mem D.isOpen.measurableSet

private theorem memL2_of_continuous {d : ℕ} (D : SmoothDomain d) {f : Ambient d → ℝ}
    (hf : Continuous f) : MemLp f 2 D.measure := by
  have := finite_domain D
  obtain ⟨M, hM⟩ := D.compactClosure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((domain_almostEverywhere D).mono fun x hx => hM x (subset_closure hx))

private theorem l2_tendsto_of_bounded {d : ℕ} (D : SmoothDomain d)
    {f : ℝ → Ambient d → ℝ} {g : Ambient d → ℝ}
    (hf : ∀ ε, MemLp (f ε) 2 D.measure) (hg : MemLp g 2 D.measure)
    (hlim : ∀ x ∈ D.carrier, Tendsto (fun ε => f ε x) (𝓝[>] 0) (𝓝 (g x)))
    {B : ℝ}
    (hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ D.carrier, ‖f ε x - g x‖ ≤ B) :
    Tendsto (fun ε => (hf ε).toLp (f ε)) (𝓝[>] 0) (𝓝 (hg.toLp g)) := by
  have := finite_domain D
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  have hI :
      Tendsto (fun ε => ∫⁻ x, ‖(f ε - g) x‖ₑ ^ (2 : ℝ) ∂D.measure)
        (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence'
      (μ := D.measure) (l := 𝓝[>] (0 : ℝ))
      (F := fun ε x => ‖(f ε - g) x‖ₑ ^ (2 : ℝ)) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal B ^ (2 : ℝ))
    simp only [lintegral_zero] at h
    apply h
    · exact Eventually.of_forall (fun ε => (ENNReal.continuous_rpow_const (y := 2)).measurable.comp_aemeasurable
      (((hf ε).sub hg).aestronglyMeasurable.aemeasurable.enorm))
    · filter_upwards [hbound] with ε hε
      filter_upwards [domain_almostEverywhere D] with x hx
      rw [← ofReal_norm]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hε x hx)) (by norm_num)
    · simp [lintegral_const, ENNReal.mul_ne_top, ENNReal.ofReal_ne_top]
    · filter_upwards [domain_almostEverywhere D] with x hx
      have hh := (hlim x hx).sub_const (g x)
      have h0 : Tendsto (fun ε => ‖f ε x - g x‖ₑ) (𝓝[>] 0) (𝓝 0) := by
        simpa using hh.enorm
      simpa [Function.comp_def] using (ENNReal.continuous_rpow_const (y := 2)).continuousAt.tendsto.comp h0
  norm_num
  simpa [Function.comp_def] using (ENNReal.continuous_rpow_const (y := 1/2)).continuousAt.tendsto.comp hI

private theorem continuous_scaledPotential {d : ℕ} (D : SmoothDomain d) (V : NonresonantPotential)
    (ε : ℝ) : Continuous (scaledPotential D V ε) := by
  unfold scaledPotential
  exact continuous_const.mul (V.smooth.continuous.comp ((Metric.continuous_infDist_pt _).div_const ε))

private theorem continuous_cross {d : ℕ} {u v : Ambient d → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) : Continuous (cross u v) := by
  unfold cross
  exact continuous_finsetSum _ fun i _ => (smooth_partial i hu).continuous.mul
    (smooth_partial i hv).continuous

private theorem core_approximation {d : ℕ} (D : SmoothDomain d) (V : NonresonantPotential)
    {a : Ambient d → ℝ} (ha : ContDiff ℝ ∞ a)
    (h₁ : MemLp (fun x => D.depth x * a x) 2 D.measure)
    (h₂ : MemLp (fun x => -lap (fun y => D.depth y * a y) x + (0 : ℝ) * (D.depth x * a x)) 2 D.measure) :
    Tendsto (fun ε => Metric.infDist (h₁.toLp _, h₂.toLp _)
      (dirichletGraph D (scaledPotential D V ε))) (𝓝[>] 0) (𝓝 0) := by
  let u : ℝ → Ambient d → ℝ := fun ε x => profile V ε (D.depth x) * a x
  let H : ℝ → Ambient d → ℝ := fun ε x => -lap (u ε) x + scaledPotential D V ε x * u ε x
  let u₀ : Ambient d → ℝ := fun x => D.depth x * a x
  let H₀ : Ambient d → ℝ := fun x => -lap u₀ x + (0 : ℝ) * u₀ x
  let R : Ambient d → ℝ := fun x => 2 * cross D.depth a x + lap D.depth x * a x
  have hu (ε : ℝ) : ContDiff ℝ ∞ (u ε) := ((smooth_profile V ε).comp D.smoothDepth).mul ha
  have hR : Continuous R := (continuous_const.mul (continuous_cross D.smoothDepth ha)).add
    ((smooth_lap D.smoothDepth).continuous.mul ha.continuous)
  have huLp (ε : ℝ) : MemLp (u ε) 2 D.measure := memL2_of_continuous D (hu ε).continuous
  have hHLp (ε : ℝ) : MemLp (H ε) 2 D.measure := memL2_of_continuous D
    ((smooth_lap (hu ε)).continuous.neg.add ((continuous_scaledPotential D V ε).mul (hu ε).continuous))
  have hwidth : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 ∧
      ε * V.supportBound < D.collarWidth := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos D.positiveWidth V.positiveBound))] with ε hp hq hr
    exact ⟨hp, le_of_lt hq, (lt_div_iff₀ V.positiveBound).mp hr⟩
  obtain ⟨B, C, hB, hC, hb⟩ := profile_bounds V
  obtain ⟨M, hM⟩ := D.compactClosure.exists_bound_of_continuousOn ha.continuous.continuousOn
  obtain ⟨L, hL⟩ := D.compactClosure.exists_bound_of_continuousOn
    (smooth_lap ha).continuous.continuousOn
  obtain ⟨K, hK⟩ := D.compactClosure.exists_bound_of_continuousOn hR.continuousOn
  have hD : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ D.carrier,
      ‖profile V ε (D.depth x) - D.depth x‖ ≤ B ∧
        ‖deriv (profile V ε) (D.depth x) - 1‖ ≤ C + 1 := by
    filter_upwards [hwidth] with ε ⟨he, he₁, _⟩
    intro x hx
    obtain ⟨hb₁, hb₂⟩ := hb ε (D.depth x) he (D.positiveDepth x hx).le
    exact ⟨hb₁.trans (by nlinarith),
      (norm_sub_le _ _).trans (by simpa using add_le_add_right hb₂ 1)⟩
  have hULim : Tendsto (fun ε => (huLp ε).toLp (u ε)) (𝓝[>] 0) (𝓝 (h₁.toLp u₀)) := by
    apply l2_tendsto_of_bounded D huLp h₁ (B := B * max M 0)
    · intro x hx
      exact (profile_limit V (D.positiveDepth x hx)).1.mul_const (a x)
    · filter_upwards [hD] with ε hε
      intro x hx
      change ‖profile V ε (D.depth x) * a x - D.depth x * a x‖ ≤ _
      rw [← sub_mul, norm_mul]
      exact mul_le_mul (hε x hx).1 ((hM x (subset_closure hx)).trans (le_max_left _ _))
        (norm_nonneg _) hB
  have hHLim : Tendsto (fun ε => (hHLp ε).toLp (H ε)) (𝓝[>] 0) (𝓝 (h₂.toLp H₀)) := by
    apply l2_tendsto_of_bounded D hHLp h₂ (B := B * max L 0 + (C + 1) * max K 0)
    · intro x hx
      obtain ⟨hF, hF'⟩ := profile_limit V (D.positiveDepth x hx)
      have hlimit := ((hF.mul_const (lap a x)).add (hF'.mul_const (R x))).neg
      change Tendsto (fun ε => H ε x) (𝓝[>] 0) (𝓝 (H₀ x))
      rw [show H₀ x = -(D.depth x * lap a x + 1 * R x) by
        simp only [H₀, u₀, zero_mul, add_zero, lap_depth_mul D.smoothDepth ha, R, one_mul, add_assoc]]
      refine (tendsto_congr' ?_).mp hlimit
      filter_upwards [hwidth] with ε ⟨he, _, hw⟩
      exact (layer_operator D V he hw ha hx).symm
    · filter_upwards [hwidth, hD] with ε ⟨he, _, hw⟩ hε
      intro x hx
      rw [show H ε x = _ from layer_operator D V he hw ha hx]
      simp only [zero_mul, add_zero, lap_depth_mul D.smoothDepth ha]
      have hdiff :
          -(profile V ε (D.depth x) * lap a x +
            deriv (profile V ε) (D.depth x) * R x) -
            -(D.depth x * lap a x + 2 * cross D.depth a x + lap D.depth x * a x) =
          -((profile V ε (D.depth x) - D.depth x) * lap a x +
            (deriv (profile V ε) (D.depth x) - 1) * R x) := by dsimp [R]; ring
      change ‖_ - -(D.depth x * lap a x + 2 * cross D.depth a x + lap D.depth x * a x)‖ ≤ _
      rw [hdiff, norm_neg]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul]
      exact add_le_add
        (mul_le_mul (hε x hx).1 ((hL x (subset_closure hx)).trans (le_max_left _ _))
          (norm_nonneg _) hB)
        (mul_le_mul (hε x hx).2 ((hK x (subset_closure hx)).trans (le_max_left _ _))
          (norm_nonneg _) (by positivity))
  let pair (ε : ℝ) : D.L2 × D.L2 := ((huLp ε).toLp _, (hHLp ε).toLp _)
  have hpair : Tendsto pair (𝓝[>] 0) (𝓝 (h₁.toLp u₀, h₂.toLp H₀)) := hULim.prodMk_nhds hHLim
  have hp (ε : ℝ) (he : 0 < ε) : pair ε ∈ dirichletGraph D (scaledPotential D V ε) := by
    apply subset_closure
    let f : Ambient d → ℝ := fun x => V.boundaryFactor (D.depth x / ε) * a x
    have hf : ContDiff ℝ ∞ f := (V.smoothFactor.comp (D.smoothDepth.div_const ε)).mul ha
    have hfun : u ε = (fun x => D.depth x * f x) := by
      funext x
      dsimp [u, f, profile]
      rw [V.factor]
      field_simp
    refine ⟨f, hf, hfun ▸ huLp ε, ?_, ?_⟩
    · rw [← hfun]
      exact hHLp ε
    · dsimp [pair]
      congr
      simp_all [H]
  have hdist : Tendsto (fun ε => dist (h₁.toLp u₀, h₂.toLp H₀) (pair ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (h₁.toLp u₀, h₂.toLp H₀))).dist hpair
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdist
    (Eventually.of_forall (fun _ => Metric.infDist_nonneg))
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact Metric.infDist_le_dist_of_mem (hp ε he)

private theorem full_graph {d : ℕ} (D : SmoothDomain d) (V : NonresonantPotential) :
    GraphConverges (fun ε => dirichletGraph D (scaledPotential D V ε)) (dirichletGraph D 0) := by
  intro q hq
  rw [Metric.tendsto_nhds]
  intro ρ hρ
  obtain ⟨p, hp, hqp⟩ := Metric.mem_closure_iff.mp hq (ρ / 2) (by positivity)
  obtain ⟨a, ha, h₁, h₂, rfl⟩ := hp
  have h := core_approximation D V ha h₁ h₂
  filter_upwards [Metric.tendsto_nhds.mp h (ρ / 2) (by positivity)] with ε hε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hε ⊢
  exact lt_of_le_of_lt Metric.infDist_le_infDist_add_dist ((add_lt_add hε hqp).trans_eq (by ring))

private theorem convergence_at_i {E : Type*} [NormedAddCommGroup E]
    {G : ℝ → Set (E × E)} {G₀ : Set (E × E)}
    (h : GraphConverges G G₀) {R : ℝ → E × E → E × E} {R₀ : E × E → E × E}
    (hR : ∀ ε > 0, DirichletResolvent (G ε) (R ε)) (hR₀ : DirichletResolvent G₀ R₀)
    (f : E × E) : Tendsto (fun ε => R ε f) (𝓝[>] 0) (𝓝 (R₀ f)) := by
  let q := R₀ f
  obtain ⟨hA, hB⟩ := hR₀.inGraph f
  rw [Metric.tendsto_nhds]
  intro ρ hρ
  have hρ' : 0 < ρ / 6 := by positivity
  filter_upwards [self_mem_nhdsWithin,
    Metric.tendsto_nhds.mp (h _ hA) (ρ / 6) hρ',
    Metric.tendsto_nhds.mp (h _ hB) (ρ / 6) hρ'] with ε hε ha hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at ha hb
  have hRε := hR ε hε
  have hne : (G ε).Nonempty := ⟨_, (hRε.inGraph f).1⟩
  obtain ⟨a, haG, ha⟩ := (Metric.infDist_lt_iff hne).mp ha
  obtain ⟨b, hbG, hb⟩ := (Metric.infDist_lt_iff hne).mp hb
  rw [Prod.dist_eq, max_lt_iff] at ha hb
  let f' := (a.2 - b.1, b.2 + a.1)
  have hRf' : R ε f' = (a.1, b.1) := hRε.inverse a b haG hbG
  have hf₁ : dist f.1 f'.1 ≤ dist (f.1 + q.2) a.2 + dist q.2 b.1 := by
    simp only [dist_eq_norm, f']
    rw [show f.1 - (a.2 - b.1) = (f.1 + q.2 - a.2) - (q.2 - b.1) by abel]
    exact norm_sub_le _ _
  have hf₂ : dist f.2 f'.2 ≤ dist (f.2 - q.1) b.2 + dist q.1 a.1 := by
    simp only [dist_eq_norm, f']
    rw [show f.2 - (b.2 + a.1) = (f.2 - q.1 - b.2) + (q.1 - a.1) by abel]
    exact norm_add_le _ _
  have hf : dist f f' < ρ / 3 := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hf₁.trans_lt (by linarith [ha.2, hb.1]), hf₂.trans_lt (by linarith [hb.2, ha.1])⟩
  have hq : dist (R ε f') q < ρ / 6 := by
    rw [hRf', dist_comm, Prod.dist_eq, max_lt_iff]
    exact ⟨ha.1, hb.1⟩
  have hL := hRε.lipschitz.dist_le_mul f f'
  norm_num at hL
  exact (dist_triangle _ (R ε f') _).trans_lt (by linarith)


theorem OMA.solution : type_of% @OMA.S_arxiv_2505_02480.main := by
  intro d _ D V R₀ R h₀ h f
  exact convergence_at_i (full_graph D V) h h₀ f

end
