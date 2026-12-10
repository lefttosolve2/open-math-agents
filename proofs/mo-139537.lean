import OMAStatements.S_mo_139537

/-!
Proof for https://mathoverflow.net/questions/139537 (Winton).
Credit: @SimonkingCat

The randomness is one-dimensional, even though the output is complex.
First reconstruct the probability law by deterministic finite sums, then
control its range and the probability of each individual output.
-/

open Filter Set MeasureTheory ProbabilityTheory OMA.S_mo_139537
open scoped Topology NNReal ENNReal Matrix.Norms.Operator BoundedContinuousFunction Classical
noncomputable section

namespace PropagatorLaw

def idx (m : ℕ) (x : ℝ) : ℤ := ⌊x * ((m : ℝ) + 1)⌋

lemma cell_iff (m : ℕ) (x : ℝ) (j : ℤ) : x ∈ cell m j ↔ idx m x = j := by
  have hd : 0 < (m : ℝ) + 1 := by positivity
  simp only [cell, mem_Ico, node, div_le_iff₀ hd, lt_div_iff₀ hd, Int.cast_add,
    Int.cast_one, idx, Int.floor_eq_iff]

lemma grid_eventually (x : ℝ) : ∀ᶠ m in atTop, idx m x ∈ grid m := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop |x|)]
    with m hm
  have hd : 0 < (m : ℝ) + 1 := by positivity
  obtain ⟨hl, hu⟩ := abs_le.mp hm
  rw [grid, Finset.mem_Icc, idx]
  constructor
  · rw [Int.le_floor]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hl hd.le]
  · apply le_of_lt
    rw [Int.floor_lt]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hu hd.le]

lemma node_limit (x : ℝ) :
    Tendsto (fun m => node m (idx m x)) atTop (𝓝 x) := by
  have hl : Tendsto (fun m : ℕ => x - 1 / ((m : ℝ) + 1)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards with m
    have h := ((cell_iff m x (idx m x)).2 rfl).2
    rw [node, Int.cast_add, Int.cast_one, add_div] at h
    exact sub_le_iff_le_add.mpr h.le
  · filter_upwards with m
    exact ((cell_iff m x (idx m x)).2 rfl).1

def step (f : ℝ → ℂ) (g : ℂ →ᵇ ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ grid m, (cell m j).indicator (fun _ => g (f (node m j))) x

lemma step_eq (f : ℝ → ℂ) (g : ℂ →ᵇ ℝ) (m : ℕ) (x : ℝ) :
    step f g m x = if idx m x ∈ grid m then g (f (node m (idx m x))) else 0 := by
  simp only [step, indicator, cell_iff]
  rw [Finset.sum_ite_eq]

lemma rule_limit (v : ℝ≥0) {f : ℝ → ℂ} (hf : Continuous f) (g : ℂ →ᵇ ℝ) :
    Tendsto (rule v f g) atTop (𝓝 (∫ z, g z ∂((gaussianReal 0 v).map f))) := by
  let μ := gaussianReal 0 v
  have hpiece (m : ℕ) (j : ℤ) :
      Integrable ((cell m j).indicator (fun _ => g (f (node m j)))) μ :=
    (integrable_const _).indicator measurableSet_Ico
  have hstep (m : ℕ) : Integrable (step f g m) μ := by
    exact integrable_finsetSum _ (fun j _ => hpiece m j)
  have eval_rule (m : ℕ) : rule v f g m = ∫ x, step f g m x ∂μ := by
    unfold step
    rw [integral_finsetSum _ (fun j _ => hpiece m j)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [integral_indicator_const _ (show MeasurableSet (cell m j) from measurableSet_Ico),
        smul_eq_mul]
  rw [integral_map hf.measurable.aemeasurable g.continuous.aestronglyMeasurable,
    show rule v f g = fun m => ∫ x, step f g m x ∂μ from funext eval_rule]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
    (fun m => (hstep m).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro m
    refine ae_of_all μ fun x => ?_
    rw [step_eq]
    split
    · exact g.norm_coe_le_norm _
    · simpa only [norm_zero] using norm_nonneg g
  · refine ae_of_all μ fun x => ?_
    have h := (g.continuous.continuousAt.tendsto.comp
      (hf.continuousAt.tendsto.comp (node_limit x)))
    apply h.congr'
    filter_upwards [grid_eventually x] with m hm
    simp only [Function.comp_apply, step_eq, if_pos hm]

lemma law_iff (v : ℝ≥0) {f : ℝ → ℂ} (hf : Continuous f)
    (ρ : Measure ℂ) [IsProbabilityMeasure ρ] :
    ρ = (gaussianReal 0 v).map f ↔
      ∀ g : ℂ →ᵇ ℝ, Tendsto (rule v f g) atTop (𝓝 (∫ z, g z ∂ρ)) := by
  constructor
  · rintro rfl g
    exact rule_limit v hf g
  · intro h
    exact ext_of_forall_integral_eq_of_IsFiniteMeasure
      fun g => tendsto_nhds_unique (h g) (rule_limit v hf g)

lemma entry_analytic {n : ℕ} (k : Fin n → ℝ) (c : Matrix (Fin n) (Fin n) ℝ)
    (t : ℕ) (p q : Fin n) : AnalyticOnNhd ℝ (entry k c t p q) univ := by
  intro x _
  have hgen : AnalyticAt ℝ (generator k c t) x := by
    unfold generator
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have he := (NormedSpace.exp_analytic (𝕂 := ℝ) (generator k c t x)).comp hgen
  let L := (Matrix.entryLinearMap ℝ ℂ p q).toContinuousLinearMap
  exact (L.analyticAt _).comp he

lemma on_curve {f : ℝ → ℂ} (hf : AnalyticOnNhd ℝ f univ) (μ : Measure ℝ) :
    volume (range f) = 0 ∧ μ.map f (range f)ᶜ = 0 := by
  have hc : Continuous f := (hf.contDiff (n := 1)).continuous
  constructor
  · have hd := (hf.contDiff (n := 1)).dimH_range_le
    have habs := Measure.absolutelyContinuous_isAddHaarMeasure (volume : Measure ℂ)
      (Measure.hausdorffMeasure (Module.finrank ℝ ℂ))
    apply habs
    rw [Complex.finrank_real_complex]
    have hdim : dimH (range f) < ((2 : ℝ≥0) : ℝ≥0∞) := by
      apply lt_of_le_of_lt hd
      rw [Module.finrank_self]
      norm_num
    simpa using (hausdorffMeasure_of_dimH_lt hdim)
  · obtain ⟨K, hK, hcov⟩ := isSigmaCompact_range hc
    have hm : MeasurableSet (range f) := by
      rw [← hcov]
      exact MeasurableSet.iUnion fun j => (hK j).measurableSet
    rw [Measure.map_apply hc.measurable hm.compl]
    simp [preimage_compl]

lemma atom_formula {f : ℝ → ℂ} (hf : AnalyticOnNhd ℝ f univ)
    (v : ℝ≥0) (hv : v ≠ 0) (z : ℂ) :
    (gaussianReal 0 v).map f {z} = if ∀ x, f x = z then 1 else 0 := by
  have hc : Continuous f := (hf.contDiff (n := 1)).continuous
  rw [Measure.map_apply hc.measurable (measurableSet_singleton z)]
  split_ifs with h
  · have he : f = fun _ => z := funext h
    simp [he]
  · have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
    have hg : AnalyticOnNhd ℝ (fun _ : ℝ => z) univ := fun _ _ => analyticAt_const
    rcases hf.eqOn_or_eventually_ne_of_preconnected hg isPreconnected_univ with e | e
    · exact (h (fun x => e (mem_univ x))).elim
    · have ha : ∀ᵐ x ∂(gaussianReal 0 v), f x ≠ z := by
        have hle := ae_restrict_le_codiscreteWithin (μ := gaussianReal 0 v)
          (MeasurableSet.univ (α := ℝ))
        rw [Measure.restrict_univ] at hle
        exact e.filter_mono hle
      simpa only [not_not, Set.preimage, Set.mem_singleton_iff] using ae_iff.mp ha

end PropagatorLaw

open PropagatorLaw

theorem OMA.solution : type_of% @OMA.S_mo_139537.main := by
  intro n k c _hsym t _ht v p q
  have ha := entry_analytic k c t p q
  refine ⟨?_, on_curve ha (gaussianReal 0 v), fun hv z => atom_formula ha v hv z⟩
  intro ρ hρ
  exact law_iff v (ha.contDiff (n := 1)).continuous ρ

end
