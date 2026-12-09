import OMAStatements.S_mo_303603

/-
Crux: For every type X with a metric, compact topology and Borel measurable space,
every probability measure μ on X, and every sequence ν : ℕ → ProbabilityMeasure X
tending weakly to μ, for every ε > 0 there is N : ℕ such that for every n ≥ N
and every bounded continuous u : X →ᵇ ℝ with ‖u‖ ≤ 1 and LipschitzWith 1 u,
|∫ x, u x ∂(μ : Measure X) - ∫ x, u x ∂(ν n : Measure X)| < ε.
-/

open MeasureTheory BoundedContinuousFunction Filter Topology Set
open OMA.S_mo_303603
open scoped NNReal

namespace OMA

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private noncomputable def mean (u : X →ᵇ ℝ) (μ : ProbabilityMeasure X) : ℝ :=
  ∫ x, u x ∂(μ : Measure X)

private noncomputable def gap (u : X →ᵇ ℝ) (μ ν : ProbabilityMeasure X) : ℝ :=
  mean u μ - mean u ν

private theorem mean_sub (u v : X →ᵇ ℝ) (μ : ProbabilityMeasure X) :
    mean (u - v) μ = mean u μ - mean v μ := by
  exact integral_sub (u.integrable _) (v.integrable _)

private theorem abs_mean_le (u : X →ᵇ ℝ) (μ : ProbabilityMeasure X) :
    |mean u μ| ≤ ‖u‖ :=
  u.norm_integral_le_norm _

private theorem abs_gap_le (u : X →ᵇ ℝ) (μ ν : ProbabilityMeasure X) :
    |gap u μ ν| ≤ ‖u‖ + ‖u‖ :=
  (abs_sub _ _).trans (add_le_add (abs_mean_le u μ) (abs_mean_le u ν))

private theorem gap_sub (u v : X →ᵇ ℝ) (μ ν : ProbabilityMeasure X) :
    gap u μ ν - gap v μ ν = gap (u - v) μ ν := by
  simp only [gap, mean_sub]
  ring

private def blTests (X : Type) [MetricSpace X] : Set (X →ᵇ ℝ) :=
  {u | ‖u‖ ≤ 1 ∧ LipschitzWith 1 u}

private theorem blTests_totallyBounded [CompactSpace X] :
    TotallyBounded (blTests X) := by
  have he : Equicontinuous (fun u : blTests X => (u.val : X → ℝ)) := by
    apply (Metric.uniformEquicontinuous_iff.mpr ?_).equicontinuous
    intro ε hε
    refine ⟨ε, hε, fun x y hxy u => lt_of_le_of_lt ?_ hxy⟩
    simpa using u.property.2.dist_le_mul x y
  have hc := BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) 1)
    (isCompact_closedBall _ _) (blTests X) (fun u x hu => by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        (u.norm_coe_le_norm x).trans hu.1) he
  exact hc.totallyBounded.subset subset_closure

private theorem uniform_bl_gap [CompactSpace X] (μ : ProbabilityMeasure X)
    (ν : ℕ → ProbabilityMeasure X) (h : Tendsto ν atTop (𝓝 μ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ blTests X, |gap u μ (ν n)| < ε := by
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp
    (blTests_totallyBounded (X := X)) (ε / 4) (by positivity)
  have hpoint := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
  have hev : ∀ᶠ n in atTop, ∀ v ∈ t, |gap v μ (ν n)| < ε / 4 := by
    refine ht.eventually_all.mpr fun v _ => ?_
    have hv : Tendsto (fun n => gap v μ (ν n)) atTop (𝓝 0) := by
      simpa only [gap, mean, sub_self] using
        (tendsto_const_nhds (x := ∫ x, v x ∂(μ : Measure X))).sub (hpoint v)
    simpa only [Real.dist_eq, sub_zero] using
      (Metric.tendsto_nhds.mp hv (ε / 4) (by positivity))
  filter_upwards [hev] with n hn u hu
  obtain ⟨v, hv, huv⟩ := mem_iUnion₂.mp (hcover hu)
  have hnorm : ‖u - v‖ < ε / 4 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using huv
  have ha := abs_gap_le (u - v) μ (ν n)
  have hb := hn v hv
  calc
    |gap u μ (ν n)| ≤ |gap (u - v) μ (ν n)| + |gap v μ (ν n)| := by
      rw [← gap_sub]
      simpa only [sub_add_cancel] using
        abs_add_le (gap u μ (ν n) - gap v μ (ν n)) (gap v μ (ν n))
    _ < ε := by linarith

private def tvTests (X : Type) [MetricSpace X] : Set (X →ᵇ ℝ) :=
  {u | ‖u‖ ≤ 1}

private theorem tv_zero : (0 : X →ᵇ ℝ) ∈ tvTests X := by
  simp [tvTests]

private theorem bl_zero : (0 : X →ᵇ ℝ) ∈ blTests X := by
  exact ⟨by simp, LipschitzWith.const' 0⟩

private theorem bl_subset_tv : blTests X ⊆ tvTests X := fun _ hu => hu.1

private theorem tv_neg (u : X →ᵇ ℝ) (hu : u ∈ tvTests X) : -u ∈ tvTests X := by
  simpa [tvTests] using hu

private theorem bl_neg (u : X →ᵇ ℝ) (hu : u ∈ blTests X) : -u ∈ blTests X := by
  exact ⟨by simpa using hu.1, hu.2.neg⟩

private noncomputable def testDist (A : Set (X →ᵇ ℝ)) (μ ν : ProbabilityMeasure X) : ℝ :=
  sSup ((fun u => |gap u μ ν|) '' A)

private theorem testDist_le {A : Set (X →ᵇ ℝ)} (h0 : 0 ∈ A)
    {μ ν : ProbabilityMeasure X} {c : ℝ} (h : ∀ u ∈ A, |gap u μ ν| ≤ c) :
    testDist A μ ν ≤ c := by
  apply csSup_le ⟨_, mem_image_of_mem _ h0⟩
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

private theorem abs_gap_le_testDist {A : Set (X →ᵇ ℝ)}
    (hA : ∀ u ∈ A, ‖u‖ ≤ 1) (μ ν : ProbabilityMeasure X) {u : X →ᵇ ℝ} (hu : u ∈ A) :
    |gap u μ ν| ≤ testDist A μ ν := by
  apply le_csSup _ (mem_image_of_mem _ hu)
  refine ⟨2, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (abs_gap_le v μ ν).trans (by linarith [hA v hv])

private theorem testDist_nonneg {A : Set (X →ᵇ ℝ)} (h0 : 0 ∈ A)
    (hA : ∀ u ∈ A, ‖u‖ ≤ 1) (μ ν : ProbabilityMeasure X) :
    0 ≤ testDist A μ ν :=
  (abs_nonneg _).trans (abs_gap_le_testDist hA μ ν h0)

private theorem testDist_self {A : Set (X →ᵇ ℝ)} (h0 : 0 ∈ A)
    (hA : ∀ u ∈ A, ‖u‖ ≤ 1) (μ : ProbabilityMeasure X) :
    testDist A μ μ = 0 := by
  refine le_antisymm (testDist_le h0 ?_) (testDist_nonneg h0 hA μ μ)
  intro u _
  simp [gap]

private theorem testDist_comm (A : Set (X →ᵇ ℝ)) (μ ν : ProbabilityMeasure X) :
    testDist A μ ν = testDist A ν μ := by
  unfold testDist
  congr 2
  funext u
  exact abs_sub_comm _ _

private theorem testDist_triangle {A : Set (X →ᵇ ℝ)} (h0 : 0 ∈ A)
    (hA : ∀ u ∈ A, ‖u‖ ≤ 1) (μ ν ξ : ProbabilityMeasure X) :
    testDist A μ ξ ≤ testDist A μ ν + testDist A ν ξ := by
  apply testDist_le h0
  intro u hu
  rw [show gap u μ ξ = gap u μ ν + gap u ν ξ by unfold gap; ring]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_gap_le_testDist hA μ ν hu) (abs_gap_le_testDist hA ν ξ hu))

private theorem gap_neg (u : X →ᵇ ℝ) (μ ν : ProbabilityMeasure X) :
    gap (-u) μ ν = -gap u μ ν := by
  simp only [gap, mean, BoundedContinuousFunction.coe_neg, integral_neg']
  ring

private def pairFamily (A : Set (X →ᵇ ℝ)) : Set (X × X →ᵇ ℝ) :=
  {f | ∃ u ∈ A, ∀ x y, f (x, y) = u x - u y}

private theorem integral_pair_eq (μ ν : ProbabilityMeasure X) (f : X × X →ᵇ ℝ)
    (u : X →ᵇ ℝ) (hf : ∀ x y, f (x, y) = u x - u y) :
    (∫ p, f p ∂((μ : Measure X).prod (ν : Measure X))) = gap u μ ν := by
  have hfst : Integrable (fun p : X × X => u p.1) ((μ : Measure X).prod (ν : Measure X)) :=
    measurePreserving_fst.integrable_comp_of_integrable (u.integrable _)
  have hsnd : Integrable (fun p : X × X => u p.2) ((μ : Measure X).prod (ν : Measure X)) :=
    measurePreserving_snd.integrable_comp_of_integrable (u.integrable _)
  have he : (f : X × X → ℝ) = fun p => u p.1 - u p.2 := by
    funext p
    exact hf p.1 p.2
  rw [he, integral_sub hfst hsnd, integral_fun_fst, integral_fun_snd]
  simp [gap, mean, measureReal_def]

private theorem dF_eq_testDist {A : Set (X →ᵇ ℝ)} (h0 : 0 ∈ A)
    (hA : ∀ u ∈ A, ‖u‖ ≤ 1) (hneg : ∀ u ∈ A, -u ∈ A) (μ ν : ProbabilityMeasure X) :
    dF (pairFamily A) μ ν = testDist A μ ν := by
  let values := (fun u => gap u μ ν) '' A
  have hvalues :
      (fun f : X × X →ᵇ ℝ => ∫ p, f p ∂((μ : Measure X).prod (ν : Measure X))) ''
        pairFamily A = values := by
    ext r
    constructor
    · rintro ⟨f, ⟨u, hu, hf⟩, rfl⟩
      exact ⟨u, hu, (integral_pair_eq μ ν f u hf).symm⟩
    · rintro ⟨u, hu, rfl⟩
      let f := u.compContinuous ContinuousMap.fst - u.compContinuous ContinuousMap.snd
      have hf : ∀ x y, f (x, y) = u x - u y := fun _ _ => rfl
      exact ⟨f, ⟨u, hu, hf⟩, integral_pair_eq μ ν f u hf⟩
  rw [dF, hvalues]
  have hb : BddAbove values := by
    refine ⟨2, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (le_abs_self _).trans ((abs_gap_le u μ ν).trans (by linarith [hA u hu]))
  have hne : values.Nonempty := ⟨_, mem_image_of_mem _ h0⟩
  refine le_antisymm (csSup_le hne ?_) (testDist_le h0 ?_)
  · rintro _ ⟨u, hu, rfl⟩
    exact (le_abs_self _).trans (abs_gap_le_testDist hA μ ν hu)
  · intro u hu
    refine abs_le.mpr ⟨?_, le_csSup hb ⟨u, hu, rfl⟩⟩
    have hn : -gap u μ ν ≤ sSup values := by
      rw [← gap_neg]
      exact le_csSup hb ⟨-u, hneg u hu, rfl⟩
    linarith

private theorem gap_smul (c : ℝ) (u : X →ᵇ ℝ) (μ ν : ProbabilityMeasure X) :
    gap (c • u) μ ν = c * gap u μ ν := by
  simp only [gap, mean, BoundedContinuousFunction.coe_smul, integral_smul]
  simp only [smul_eq_mul, mul_sub]

private theorem normalize_test (u : X →ᵇ ℝ) (L : ℝ≥0) (hu : LipschitzWith L u) :
    ∃ (C : ℝ) (v : X →ᵇ ℝ), 0 < C ∧ v ∈ blTests X ∧ u = C • v := by
  let C : ℝ := max 1 (max ‖u‖ (L : ℝ))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have huC : ‖u‖ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hLC : (L : ℝ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hi : 0 < C⁻¹ := inv_pos.mpr hC
  let v : X →ᵇ ℝ := C⁻¹ • u
  refine ⟨C, v, hC, ⟨?_, ?_⟩, ?_⟩
  · change ‖C⁻¹ • u‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi]
    calc
      C⁻¹ * ‖u‖ ≤ C⁻¹ * C := mul_le_mul_of_nonneg_left huC hi.le
      _ = 1 := inv_mul_cancel₀ hC.ne'
  · apply LipschitzWith.mk_one
    intro x y
    change dist (C⁻¹ * u x) (C⁻¹ * u y) ≤ dist x y
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hi, ← Real.dist_eq]
    calc
      C⁻¹ * dist (u x) (u y) ≤ C⁻¹ * ((L : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left (hu.dist_le_mul x y) hi.le
      _ ≤ C⁻¹ * (C * dist x y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLC dist_nonneg) hi.le
      _ = dist x y := by rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  · change u = C • (C⁻¹ • u)
    rw [smul_smul, mul_inv_cancel₀ hC.ne', one_smul]

private theorem weak_of_bl_testDist (μ : ProbabilityMeasure X) (ν : ℕ → ProbabilityMeasure X)
    (h : Tendsto (fun n => testDist (blTests X) μ (ν n)) atTop (𝓝 0)) :
    Tendsto ν atTop (𝓝 μ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨B, hB⟩ ⟨L, hL⟩
  let u : X →ᵇ ℝ := ⟨⟨f, hL.continuous⟩, ⟨B, hB⟩⟩
  obtain ⟨C, v, hC, hv, huv⟩ := normalize_test u L hL
  have hlim : Tendsto (fun n => C * testDist (blTests X) μ (ν n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul C
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim
  rw [Real.dist_eq, abs_sub_comm]
  change |gap u μ (ν n)| ≤ C * testDist (blTests X) μ (ν n)
  rw [huv, gap_smul, abs_mul, abs_of_pos hC]
  exact mul_le_mul_of_nonneg_left (abs_gap_le_testDist (fun _ hw => hw.1) μ (ν n) hv) hC.le

private theorem weak_of_tv_testDist (μ : ProbabilityMeasure X) (ν : ℕ → ProbabilityMeasure X)
    (h : Tendsto (fun n => testDist (tvTests X) μ (ν n)) atTop (𝓝 0)) :
    Tendsto ν atTop (𝓝 μ) := by
  apply weak_of_bl_testDist μ ν
  refine squeeze_zero (fun n => testDist_nonneg bl_zero (fun _ hu => hu.1) μ (ν n))
    (fun n => ?_) h
  apply testDist_le bl_zero
  intro u hu
  exact abs_gap_le_testDist (fun _ hw => hw) μ (ν n) (bl_subset_tv hu)

private theorem bl_testDist_of_weak [CompactSpace X] (μ : ProbabilityMeasure X)
    (ν : ℕ → ProbabilityMeasure X) (h : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (fun n => testDist (blTests X) μ (ν n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [uniform_bl_gap μ ν h (ε / 2) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (testDist_nonneg bl_zero (fun _ hu => hu.1) μ (ν n))]
  exact (testDist_le bl_zero (fun u hu => (hn u hu).le)).trans_lt (by linarith)

private theorem testDist_metric {A : Set (X →ᵇ ℝ)} (h0 : 0 ∈ A)
    (hA : ∀ u ∈ A, ‖u‖ ≤ 1)
    (hweak : ∀ (μ : ProbabilityMeasure X) (ν : ℕ → ProbabilityMeasure X),
      Tendsto (fun n => testDist A μ (ν n)) atTop (𝓝 0) → Tendsto ν atTop (𝓝 μ)) :
    IsMetricOn (testDist A) := by
  refine ⟨testDist_nonneg h0 hA, testDist_comm A, ?_, testDist_triangle h0 hA⟩
  intro μ ν
  constructor
  · intro h
    have hh : Tendsto (fun _ : ℕ => testDist A μ ν) atTop (𝓝 0) := h.symm ▸ tendsto_const_nhds
    exact tendsto_nhds_unique (hweak μ (fun _ => ν) hh) tendsto_const_nhds
  · rintro rfl
    exact testDist_self h0 hA μ

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_303603.main := by
  intro X _ _ _ _
  have hTV : dF (FTV X) = testDist (tvTests X) := by
    funext μ ν
    exact dF_eq_testDist tv_zero (fun _ hu => hu) tv_neg μ ν
  have hBLFamily : FBL X = pairFamily (blTests X) := by
    ext f
    simp only [FBL, pairFamily, blTests, mem_setOf_eq, and_assoc]
  have hBL : dF (FBL X) = testDist (blTests X) := by
    rw [hBLFamily]
    funext μ ν
    exact dF_eq_testDist bl_zero (fun _ hu => hu.1) bl_neg μ ν
  rw [hTV, hBL]
  have ht := testDist_metric (X := X) tv_zero (fun _ hu => hu) weak_of_tv_testDist
  have hb := testDist_metric (X := X) bl_zero (fun _ hu => hu.1) weak_of_bl_testDist
  refine ⟨ht, hb, weak_of_tv_testDist, fun μ ν => ⟨weak_of_bl_testDist μ ν,
    bl_testDist_of_weak μ ν⟩, ?_⟩
  intro μ
  refine ⟨(ht.2.2.1 μ μ).mpr rfl, (hb.2.2.1 μ μ).mpr rfl, ?_⟩
  intro ν hne
  exact ⟨lt_of_le_of_ne (ht.1 μ ν) (fun h => hne ((ht.2.2.1 μ ν).mp h.symm).symm),
    lt_of_le_of_ne (hb.1 μ ν) (fun h => hne ((hb.2.2.1 μ ν).mp h.symm).symm)⟩
