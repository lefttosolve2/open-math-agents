import OMAStatements.S_mo_290315

open Filter Set MeasureTheory Metric TopologicalSpace
open scoped Topology ENNReal NNReal

namespace OMA.X_mo_290315

def shiftSet (A : Set ℝ) (x : ℝ) : Set ℝ := {y | y - x ∈ A}

theorem shiftSet_eq (A : Set ℝ) (x : ℝ) :
    shiftSet A x = (fun y => y + x) '' A := by
  ext y
  constructor
  · intro hy
    exact ⟨y - x, hy, sub_add_cancel _ _⟩
  · rintro ⟨z, hz, rfl⟩
    simpa [shiftSet] using hz

theorem shiftSet_measurable {A : Set ℝ} (hA : MeasurableSet A) (x : ℝ) :
    MeasurableSet (shiftSet A x) :=
  hA.preimage (measurable_id.sub_const x)

theorem jointMassOpen {U : Set ℝ} (hU : IsOpen U) (b : ℝ≥0∞) :
    IsOpen {p : ProbabilityMeasure ℝ × ℝ | b < (p.1 : Measure ℝ) (shiftSet U p.2)} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨μ,t⟩ ht
  let F : ℕ → Set ℝ := fun n => U ∩ {x | closedBall x (1 / (n+1 : ℝ)) ⊆ U}
  let V : ℕ → Set ℝ := fun n => interior (F n)
  have hp (n : ℕ) : 0 < (1 : ℝ) / (n+1 : ℝ) := by positivity
  have hF : Monotone F := by
    intro m n hmn x hx
    refine ⟨hx.1, ?_⟩
    exact (closedBall_subset_closedBall (by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (Nat.add_le_add_right hmn 1))).trans hx.2
  have hV : Monotone V := fun _ _ hmn => interior_mono (hF hmn)
  have hu : (⋃ n, V n) = U := by
    apply Subset.antisymm
    · exact iUnion_subset fun n => interior_subset.trans inter_subset_left
    · intro x hx
      obtain ⟨r,hr,hsub⟩ := isOpen_iff.mp hU x hx
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < r/2 by positivity)
      refine mem_iUnion.mpr ⟨n, mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [ball_mem_nhds x (show 0 < r/2 by positivity)] with y hy
      refine ⟨hsub (mem_ball.mpr (by linarith [mem_ball.mp hy])), ?_⟩
      intro z hz
      apply hsub
      exact mem_ball.mpr (by
        have hzy := mem_closedBall.mp hz
        linarith [dist_triangle z y x, mem_ball.mp hy])
  have hshiftV : (⋃ n, shiftSet (V n) t) = shiftSet U t := by
    ext x
    simp only [mem_iUnion, shiftSet, mem_setOf_eq, ← hu]
  have hadd : ∀ n, IsOpen (shiftSet (V n) t) :=
    fun n => isOpen_interior.preimage (continuous_id.sub continuous_const)
  have hmono : Monotone (fun n => shiftSet (V n) t) := fun _ _ hmn x hx => hV hmn hx
  have hh : b < ⨆ n, (μ : Measure ℝ) (shiftSet (V n) t) := by
    rw [← hmono.measure_iUnion, hshiftV]
    exact ht
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp hh
  have hnOpen : {ν : ProbabilityMeasure ℝ | b < (ν : Measure ℝ) (shiftSet (V n) t)} ∈ 𝓝 μ := by
    have hh' := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (μ := μ) (μs := id) tendsto_id (hadd n)
    have hb' := hn.trans_le hh'
    exact eventually_lt_of_lt_liminf hb'
  refine mem_of_superset (prod_mem_nhds hnOpen (ball_mem_nhds t (hp n))) ?_
  rintro ⟨ν,s⟩ ⟨hν,hs⟩
  refine lt_of_lt_of_le hν (measure_mono ?_)
  intro x hx
  have hhx : x - t ∈ F n := interior_subset hx
  apply hhx.2
  rw [mem_closedBall, Real.dist_eq]
  have hr := mem_ball.mp hs
  rw [Real.dist_eq] at hr
  have hh' : x - s - (x - t) = -(s-t) := by ring
  rw [hh', abs_neg]
  exact hr.le

theorem jointMassClosed {K : Set ℝ} (hK : IsClosed K) (b : ℝ≥0∞) :
    IsClosed {p : ProbabilityMeasure ℝ × ℝ | b ≤ (p.1 : Measure ℝ) (shiftSet K p.2)} := by
  rw [← isOpen_compl_iff]
  have h (p : ProbabilityMeasure ℝ × ℝ) :
      (p.1 : Measure ℝ) (shiftSet K p.2) +
        (p.1 : Measure ℝ) (shiftSet Kᶜ p.2) = 1 := by
    have he : shiftSet Kᶜ p.2 = (shiftSet K p.2)ᶜ := rfl
    rw [he, measure_add_measure_compl (shiftSet_measurable hK.measurableSet _), measure_univ]
  by_cases hb : b ≤ 1
  · convert jointMassOpen hK.isOpen_compl (1 - b) using 1
    ext p
    change (¬ b ≤ (p.1 : Measure ℝ) (shiftSet K p.2)) ↔ _
    rw [not_le]
    have ha : (p.1 : Measure ℝ) (shiftSet K p.2) ≠ ∞ := measure_ne_top _ _
    have hd : (p.1 : Measure ℝ) (shiftSet Kᶜ p.2) ≠ ∞ := measure_ne_top _ _
    have hnat : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hb
    have hh := congrArg ENNReal.toReal (h p)
    rw [ENNReal.toReal_add ha hd, ENNReal.toReal_one] at hh
    change _ ↔ 1 - b < (p.1 : Measure ℝ) (shiftSet Kᶜ p.2)
    rw [← ENNReal.toReal_lt_toReal ha hnat,
      ← ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hd,
      ENNReal.toReal_sub_of_le hb ENNReal.one_ne_top, ENNReal.toReal_one]
    constructor <;> intro ht <;> linarith
  · have hh : {p : ProbabilityMeasure ℝ × ℝ | b ≤ (p.1 : Measure ℝ) (shiftSet K p.2)} = ∅ := by
      ext p
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro hp
      exact hb (hp.trans (by simpa using measure_mono (μ := (p.1 : Measure ℝ)) (subset_univ (shiftSet K p.2))))
    rw [hh, compl_empty]
    exact isOpen_univ

noncomputable def movePoint (K D : Set ℝ) (d : D) (n : ℕ) (x : ℝ) : ℝ :=
  @ite ℝ (x ∈ K) (Classical.propDecidable _) (SimpleFunc.approxOn id measurable_id D d d.2 n x) x

theorem movePoint_measurable {K : Set ℝ} (hK : MeasurableSet K)
    {D : Set ℝ} (d : D) (n : ℕ) : Measurable (movePoint K D d n) := by
  letI : DecidablePred (· ∈ K) := fun _ => Classical.propDecidable _
  exact (SimpleFunc.approxOn id measurable_id D d d.2 n).measurable.piecewise hK measurable_id

noncomputable def moveMass (μ : ProbabilityMeasure ℝ) (K : Set ℝ) (hK : MeasurableSet K)
    (D : Set ℝ) (d : D) (n : ℕ) : ProbabilityMeasure ℝ :=
  μ.map (movePoint_measurable hK d n).aemeasurable

theorem moveMass_tendsto (μ : ProbabilityMeasure ℝ) {K : Set ℝ} (hK : MeasurableSet K)
    {D : Set ℝ} (d : D) (hKD : K ⊆ closure D) :
    Tendsto (moveMass μ K hK D d) atTop (𝓝 μ) := by
  classical
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let p := movePoint K D d
  have hp n : Measurable (p n) := movePoint_measurable hK d n
  have e n : (∫ x, f x ∂(moveMass μ K hK D d n : Measure ℝ)) =
      ∫ x, f (p n x) ∂(μ : Measure ℝ) := by
    exact integral_map (hp n).aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [e]
  refine tendsto_integral_of_dominated_convergence (fun _ => (‖f‖ : ℝ))
    (fun n => (f.continuous.measurable.comp (hp n)).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    exact Eventually.of_forall fun x => f.norm_coe_le_norm (p n x)
  · refine Eventually.of_forall fun x => f.continuous.continuousAt.tendsto.comp ?_
    by_cases hx : x ∈ K
    · simpa [p, movePoint, hx] using SimpleFunc.tendsto_approxOn measurable_id d.2 (hKD hx)
    · simpa [p, movePoint, hx] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))

theorem moveMass_lower (μ : ProbabilityMeasure ℝ) {K : Set ℝ} (hK : MeasurableSet K)
    {D E : Set ℝ} (d : D) (hDE : D ⊆ E) (hE : MeasurableSet E) (n : ℕ) :
    (μ : Measure ℝ) K ≤ (moveMass μ K hK D d n : Measure ℝ) E := by
  classical
  unfold moveMass
  rw [ProbabilityMeasure.map_apply' _ _ hE]
  apply measure_mono
  intro x hx
  exact hDE (by simpa [movePoint, hx] using SimpleFunc.approxOn_mem measurable_id d.2 n x)

noncomputable def boost (μ : ProbabilityMeasure ℝ) (z : ℝ) (w : ℝ≥0∞) (hw : w ≤ 1) :
    ProbabilityMeasure ℝ :=
  ⟨(1 - w) • (μ : Measure ℝ) + w • Measure.dirac z, ⟨by
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact tsub_add_cancel_of_le hw⟩⟩

theorem boost_tendsto (μ : ProbabilityMeasure ℝ) (z : ℝ)
    {w : ℕ → ℝ≥0∞} (hw : ∀ n, w n ≤ 1) (hl : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n => boost μ z (w n) (hw n)) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
  intro f
  have he n : (∫⁻ x, (f x : ℝ≥0∞) ∂(boost μ z (w n) (hw n) : Measure ℝ)) =
      ((1 : ℝ≥0∞) - w n) * (∫⁻ x, (f x : ℝ≥0∞) ∂(μ : Measure ℝ)) +
        w n * (f z : ℝ≥0∞) := by
    simp [boost, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  simp_rw [he]
  obtain ⟨B, hB⟩ := f.bounded
  let C : ℝ≥0 := ⟨f 0 + max B 0, by positivity⟩
  have hfC (x : ℝ) : f x ≤ C := by
    have hx := hB x 0
    change dist (↑(f x) : ℝ) ↑(f 0) ≤ B at hx
    rw [Real.dist_eq] at hx
    exact_mod_cast (show (f x : ℝ) ≤ f 0 + max B 0 by
      linarith [le_abs_self ((f x : ℝ) - f 0), le_max_left B 0])
  have hi : (∫⁻ x, (f x : ℝ≥0∞) ∂(μ : Measure ℝ)) ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := C))
    simpa using (lintegral_mono (μ := (μ : Measure ℝ))
      (g := fun _ => (C : ℝ≥0∞)) fun x => ENNReal.coe_le_coe.mpr (hfC x))
  have hsub := ((ENNReal.continuous_sub_left (a := 1) ENNReal.one_ne_top).tendsto 0).comp hl
  have ha := ((ENNReal.continuous_mul_const hi).tendsto ((1 : ℝ≥0∞) - 0)).comp hsub
  have hb := ((ENNReal.continuous_mul_const (ENNReal.coe_ne_top (r := f z))).tendsto 0).comp hl
  simpa only [Function.comp_apply, tsub_zero, one_mul, zero_mul, add_zero] using ha.add hb

end OMA.X_mo_290315

open Filter Set MeasureTheory Metric TopologicalSpace
open scoped Topology ENNReal NNReal

namespace OMA.X_mo_290315

theorem cumulative_lipschitz {K : Set ℝ} (hK : IsCompact K) :
    LipschitzWith 1 (fun x => volume.real (K ∩ Iic x)) := by
  have hfin (x : ℝ) : volume (K ∩ Iic x) ≠ ∞ :=
    ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono inter_subset_left)
  have hdiff {x y : ℝ} (hxy : x ≤ y) :
      volume.real (K ∩ Iic y) - volume.real (K ∩ Iic x) ≤ y - x := by
    have he : (K ∩ Iic y) \ (K ∩ Iic x) = K ∩ Ioc x y := by
      ext z
      simp only [Set.mem_sdiff, mem_inter_iff, mem_Iic, mem_Ioc, ← not_le]
      tauto
    have hs : K ∩ Iic x ⊆ K ∩ Iic y := fun _ hz => ⟨hz.1, hz.2.trans hxy⟩
    rw [← measureReal_sdiff hs
      (hK.isClosed.measurableSet.inter measurableSet_Iic) (hfin y), he]
    have hi : volume (Ioc x y) ≠ ∞ := by rw [Real.volume_Ioc]; finiteness
    exact (measureReal_mono inter_subset_right hi).trans_eq (by
      simp [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)])
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total x y with h | h
  · have hs : K ∩ Iic x ⊆ K ∩ Iic y := fun _ hz => ⟨hz.1, hz.2.trans h⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (measureReal_mono hs (hfin y))), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hdiff h]
  · have hs : K ∩ Iic y ⊆ K ∩ Iic x := fun _ hz => ⟨hz.1, hz.2.trans h⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (measureReal_mono hs (hfin x))), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hdiff h

theorem continuous_window {K : Set ℝ} (hK : IsCompact K) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun x => volume.real (K ∩ closedBall (x - t) δ)) := by
  let f : ℝ → ℝ := fun x => volume.real (K ∩ Iic x)
  have hf : Continuous f := (cumulative_lipschitz hK).continuous
  have h (x : ℝ) :
      volume.real (K ∩ closedBall (x - t) δ) = f (x - t + δ) - f (x - t - δ) := by
    let a := x-t-δ
    let b := x-t+δ
    have he : (K ∩ Iic b) \ (K ∩ Iic a) = K ∩ Ioc a b := by
      ext z
      simp only [Set.mem_sdiff, mem_inter_iff, mem_Iic, mem_Ioc, ← not_le]
      tauto
    change _ = f b - f a
    have hs : K ∩ Iic a ⊆ K ∩ Iic b := fun _ hz => ⟨hz.1, hz.2.trans (by change x-t-δ ≤ x-t+δ; linarith)⟩
    rw [show f b - f a = volume.real (K ∩ Ioc a b) from by
      dsimp [f]
      rw [← measureReal_sdiff hs
        (hK.isClosed.measurableSet.inter measurableSet_Iic)
        (ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono inter_subset_left)), he]]
    rw [Real.closedBall_eq_Icc]
    apply measureReal_congr
    have hne : ∀ᵐ z : ℝ ∂volume, z ≠ a := by
      rw [ae_iff]
      simp [show {z : ℝ | ¬ z ≠ a} = {a} by ext; simp]
    filter_upwards [hne] with z hza
    change (z ∈ K ∧ a ≤ z ∧ z ≤ b) = (z ∈ K ∧ a < z ∧ z ≤ b)
    exact propext (by rw [lt_iff_le_and_ne]; tauto)
  rw [show (fun x => volume.real (K ∩ closedBall (x-t) δ)) = _ from funext h]
  simpa only [Function.comp_apply] using
    (hf.comp (by fun_prop : Continuous fun x : ℝ => x - t + δ)).fun_sub
      (hf.comp (by fun_prop : Continuous fun x : ℝ => x - t - δ))

theorem continuous_windowIntegral {K : Set ℝ} (hK : IsCompact K) (t : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun μ : ProbabilityMeasure ℝ =>
      ∫⁻ x, volume (K ∩ closedBall (x-t) δ) ∂(μ : Measure ℝ)) := by
  let g : ℝ → ℝ≥0 := fun x => ⟨volume.real (K ∩ closedBall (x-t) δ), ENNReal.toReal_nonneg⟩
  have hgc : Continuous g := (continuous_window hK t hδ).subtype_mk _
  have hgl (x : ℝ) : (g x : ℝ) ≤ 2 * δ := by
    change volume.real (K ∩ closedBall (x-t) δ) ≤ 2*δ
    apply (measureReal_mono inter_subset_right ((isCompact_closedBall (x-t) δ).measure_lt_top (μ := volume)).ne).trans_eq
    rw [measureReal_def, Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
  let G := BoundedContinuousFunction.mkOfBound ⟨g,hgc⟩ (2*δ) (by
    intro x y
    change dist (g x) (g y) ≤ 2*δ
    change dist (g x : ℝ) (g y : ℝ) ≤ 2*δ
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hgl y, (g x).2], by linarith [hgl x, (g y).2]⟩)
  have he (x : ℝ) : (G x : ℝ≥0∞) = volume (K ∩ closedBall (x-t) δ) := by
    change (ENNReal.ofNNReal (volume (K ∩ closedBall (x-t) δ)).toNNReal) = _
    exact ENNReal.coe_toNNReal (ne_top_of_le_ne_top hK.measure_lt_top.ne (measure_mono inter_subset_left))
  simpa only [he] using ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction G

theorem average_identity {K : Set ℝ} (hK : MeasurableSet K) (μ : ProbabilityMeasure ℝ)
    (t δ : ℝ) :
    (∫⁻ x, volume (K ∩ closedBall (x-t) δ) ∂(μ : Measure ℝ)) =
    ∫⁻ s in closedBall t δ, (μ : Measure ℝ) (shiftSet K s) := by
  classical
  let F : ℝ → ℝ → ℝ≥0∞ := fun x s => (shiftSet K s).indicator (fun _ => 1) x
  have hm : Measurable (Function.uncurry F) := by
    have he : Function.uncurry F = ({p : ℝ × ℝ | p.1 - p.2 ∈ K}).indicator (fun _ => 1) := by
      ext p
      rfl
    rw [he]
    exact measurable_const.indicator (hK.preimage (measurable_fst.sub measurable_snd))
  have hin (x : ℝ) : (∫⁻ s in closedBall t δ, F x s) =
      volume (K ∩ closedBall (x-t) δ) := by
    let R : Set ℝ := (fun s : ℝ => x-s) ⁻¹' K
    have hr : MeasurableSet R := hK.preimage (measurable_const.sub measurable_id)
    have hF : F x = R.indicator (fun _ => 1) := by ext s; rfl
    rw [hF, lintegral_indicator hr, lintegral_const, one_mul,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.restrict_apply hr]
    have he : R ∩ closedBall t δ =
        (fun s : ℝ => x-s) ⁻¹' (K ∩ closedBall (x-t) δ) := by
      ext y
      change (_ ∧ _) ↔ (_ ∧ _)
      simp only [R, mem_preimage, mem_closedBall, Real.dist_eq, mem_inter_iff]
      have he' : x-y-(x-t) = -(y-t) := by ring
      rw [he', abs_neg]
    rw [he]
    exact (volume.measurePreserving_sub_left x).measure_preimage
      (hK.inter measurableSet_closedBall).nullMeasurableSet
  have hout (s : ℝ) : (∫⁻ x, F x s ∂(μ : Measure ℝ)) = (μ : Measure ℝ) (shiftSet K s) := by
    rw [show (fun x => F x s) = (shiftSet K s).indicator (fun _ => 1) from rfl,
      lintegral_indicator (shiftSet_measurable hK _), lintegral_const, one_mul,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
  simp_rw [← hin, ← hout]
  exact lintegral_lintegral_swap hm.aemeasurable

def localPositive (K : Set ℝ) : Prop := ∀ x ∈ K, ∀ r > 0, 0 < volume (K ∩ ball x r)

def densityPts (K : Set ℝ) : Set ℝ :=
  {x ∈ K | Tendsto (fun δ : ℝ => volume (K ∩ closedBall x δ) / volume (closedBall x δ))
    (𝓝[>] 0) (𝓝 1)}

theorem dense_densityPts {K : Set ℝ} (hK : IsClosed K) (hpos : localPositive K) :
    K ⊆ closure (densityPts K) := by
  have h (x : ℝ) : ∀ᵐ y ∂volume.restrict K,
      Tendsto (fun δ : ℝ => volume (K ∩ closedBall y δ) / volume (closedBall y δ))
        (𝓝[>] 0) (𝓝 1) := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
      (μ := volume) K (1 : ℝ)] with y hy
    apply hy (fun _ => y) id tendsto_id
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with δ hδ
    exact mem_closedBall_self (by simpa using hδ.le)
  intro x hx
  rw [Metric.mem_closure_iff]
  intro r hr
  have hn : (volume.restrict K) (ball x r) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_ball, inter_comm]
    exact (hpos x hx r hr).ne'
  have hae : ∀ᵐ y ∂volume.restrict K, y ∈ densityPts K := by
    filter_upwards [ae_restrict_mem hK.measurableSet, h x] with y hy hd
    exact ⟨hy, hd⟩
  obtain ⟨y,hy,hy'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn (ae_restrict_of_ae hae)
  exact ⟨y, hy', by simpa [dist_comm] using hy⟩

end OMA.X_mo_290315

open Filter Set MeasureTheory Metric TopologicalSpace
open scoped Topology ENNReal NNReal

namespace OMA.X_mo_290315

theorem proba_complSlack {μ : ProbabilityMeasure ℝ} {U : Set ℝ}
    (hU : MeasurableSet U) {ε : ℝ≥0∞} (hε : ε ≤ 1) :
    (1 - ε < (μ : Measure ℝ) U) ↔ (μ : Measure ℝ) Uᶜ < ε := by
  have ha : (μ : Measure ℝ) U ≠ ∞ := measure_ne_top _ _
  have hb : (μ : Measure ℝ) Uᶜ ≠ ∞ := measure_ne_top _ _
  have he : ε ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hε
  have hh : (μ : Measure ℝ) U + (μ : Measure ℝ) Uᶜ = 1 := by
    rw [measure_add_measure_compl hU, measure_univ]
  have hh' := congrArg ENNReal.toReal hh
  rw [ENNReal.toReal_add ha hb, ENNReal.toReal_one] at hh'
  rw [← ENNReal.toReal_lt_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) ha,
    ← ENNReal.toReal_lt_toReal hb he, ENNReal.toReal_sub_of_le hε ENNReal.one_ne_top,
    ENNReal.toReal_one]
  constructor <;> intro h <;> linarith

theorem proba_intervalMass (μ : ProbabilityMeasure ℝ) {ε : ℝ≥0∞} (hε : 0 < ε)
    (_hε : ε ≤ 1) : ∃ R : ℝ, 1 - ε < (μ : Measure ℝ) (ball 0 R) := by
  let U : ℕ → Set ℝ := fun n => ball 0 (n : ℝ)
  have hm : Monotone U := fun _ _ h => ball_subset_ball (by exact_mod_cast h)
  have hu : (⋃ n, U n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
    exact mem_iUnion.mpr ⟨n,hn⟩
  have hh : 1 - ε < ⨆ n, (μ : Measure ℝ) (U n) := by
    rw [← hm.measure_iUnion, hu, measure_univ]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top (by norm_num) hε.ne'
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp hh
  exact ⟨n,hn⟩

theorem proba_ballMassOpen (R : ℝ) (c : ℝ≥0∞) :
    IsOpen {μ : ProbabilityMeasure ℝ | c < (μ : Measure ℝ) (ball 0 R)} := by
  have h := (jointMassOpen (isOpen_ball (x := (0 : ℝ)) (ε := R)) c).preimage
    (continuous_id.prodMk (continuous_const : Continuous (fun _ : ProbabilityMeasure ℝ => (0 : ℝ))))
  simpa only [shiftSet, sub_zero, preimage_ofPred_eq, Function.comp_apply, Prod.mk.eta, id_eq, setOf_mem_eq] using h

theorem proba_strict_eps :
    ∃ δ : ℕ → ℝ≥0∞, (∀ n, 0 < δ n ∧ δ n < 1) ∧ Tendsto δ atTop (𝓝 0) := by
  obtain ⟨δ, _, hm, ht⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ≥0∞) < 1 by norm_num)
  exact ⟨δ, hm, ht⟩

structure OpenChoice (S : Set (ProbabilityMeasure ℝ × ℝ)) where
  V : Set S
  isOpen_V : IsOpen V
  point : S
  point_mem : point ∈ V

theorem baire_closed_probaProd {S : Set (ProbabilityMeasure ℝ × ℝ)}
    (hS : IsClosed S) : BaireSpace S := by
  classical
  constructor
  intro D hD hd
  refine dense_iff_inter_open.mpr fun U hU hUne => ?_
  obtain ⟨u,hu⟩ := hUne
  obtain ⟨δ,hδ,hδlim⟩ := proba_strict_eps
  let init : OpenChoice S :=
    ⟨U ∩ Subtype.val ⁻¹' (univ ×ˢ ball u.val.2 1), hU.inter
      ((isOpen_univ.prod isOpen_ball).preimage continuous_subtype_val), u, hu, mem_univ _, by simp⟩
  have step (n : ℕ) (V : OpenChoice S) :
      ∃ (W : OpenChoice S) (R : ℝ),
        closure W.V ⊆ V.V ∩ D n ∩
          {p : S | 1 - δ n < (p.val.1 : Measure ℝ) (ball 0 R)} := by
    obtain ⟨p,hpV,hpD⟩ := (dense_iff_inter_open.mp (hd n) V.V V.isOpen_V ⟨V.point,V.point_mem⟩)
    obtain ⟨R,hR⟩ := proba_intervalMass p.val.1 (hδ n).1 (hδ n).2.le
    let Z : Set S := V.V ∩ D n ∩ {p : S | 1 - δ n < (p.val.1 : Measure ℝ) (ball 0 R)}
    have hZ : IsOpen Z := (V.isOpen_V.inter (hD n)).inter
      ((proba_ballMassOpen R (1-δ n)).preimage (continuous_fst.comp continuous_subtype_val))
    obtain ⟨W,hWo,hWp,hW⟩ := normal_exists_closure_subset
      (isClosed_singleton (x := p)) hZ (singleton_subset_iff.mpr ⟨⟨hpV,hpD⟩,hR⟩)
    exact ⟨⟨W,hWo,p,hWp (by simp)⟩,R,hW⟩
  let st : ℕ → OpenChoice S := Nat.rec init (fun n V => (step n V).choose)
  let R (n : ℕ) : ℝ := ((step n (st n)).choose_spec).choose
  have hs (n : ℕ) : closure (st (n+1)).V ⊆ (st n).V ∩ D n ∩
      {p : S | 1 - δ n < (p.val.1 : Measure ℝ) (ball 0 (R n))} :=
    ((step n (st n)).choose_spec).choose_spec
  have hanti : Antitone (fun n => (st n).V) := antitone_nat_of_succ_le fun n =>
    subset_closure.trans ((hs n).trans (inter_subset_left.trans inter_subset_left))
  let p (n : ℕ) : S := (st n).point
  have hp (n : ℕ) : p n ∈ (st n).V := (st n).point_mem
  have hrangetight : IsTightMeasureSet
      {x | ∃ ν ∈ range (fun n => (p n).val.1), (ν : Measure ℝ) = x} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨n,hn⟩ := eventually_atTop.mp (hδlim (gt_mem_nhds hε))
    have hnε : δ n < ε := hn n le_rfl
    let B : Set ℝ := closedBall 0 (R n)
    have htail (m : ℕ) (hm : n+1 ≤ m) :
        ((p m).val.1 : Measure ℝ) Bᶜ ≤ ε := by
      have hp' := hanti hm (hp m)
      have hmass := ((hs n) (subset_closure hp')).2
      have hlt := (proba_complSlack measurableSet_ball (hδ n).2.le).mp hmass
      exact (measure_mono (compl_subset_compl.mpr ball_subset_closedBall)).trans
        ((hlt.trans hnε).le)
    have hsmall (m : Fin (n+1)) :
        ∃ K : Set ℝ, IsCompact K ∧ ((p m).val.1 : Measure ℝ) Kᶜ ≤ ε := by
      let M : Measure ℝ := (p m).val.1
      obtain ⟨K,hK,hμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton_of_innerRegular (μ := M)) ε hε
      exact ⟨K,hK,hμ _ (mem_singleton_iff.mpr rfl)⟩
    choose K hK hk using hsmall
    refine ⟨B ∪ ⋃ m, K m, (isCompact_closedBall (0 : ℝ) (R n)).union (isCompact_iUnion hK), ?_⟩
    rintro _ ⟨_, ⟨m,rfl⟩, rfl⟩
    by_cases hm : n+1 ≤ m
    · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (htail m hm)
    · let j : Fin (n+1) := ⟨m, by omega⟩
      exact (measure_mono (compl_subset_compl.mpr
        ((subset_iUnion K j).trans subset_union_right))).trans (hk j)
  let C : Set (ProbabilityMeasure ℝ × ℝ) :=
    closure (range (fun n => (p n).val.1)) ×ˢ closedBall u.val.2 1
  have hc : IsCompact C :=
    (isCompact_closure_of_isTightMeasureSet hrangetight).prod (isCompact_closedBall u.val.2 1)
  have hpc (n : ℕ) : (p n).val ∈ C := by
    refine ⟨subset_closure (mem_range_self n), ?_⟩
    exact ball_subset_closedBall (hanti (Nat.zero_le n) (hp n)).2.2
  let E : Set S := Subtype.val ⁻¹' C
  have he : IsCompact E := hS.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  let T (n : ℕ) : Set S := E ∩ closure (st (n+1)).V
  obtain ⟨q,hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun n => inter_subset_inter_right E (closure_mono (hanti (Nat.le_succ (n+1)))))
    (fun n => ⟨p (n+1), hpc (n+1), subset_closure (hp (n+1))⟩)
    (he.inter_right isClosed_closure)
    (fun _ => he.isClosed.inter isClosed_closure)
  rw [mem_iInter] at hq
  exact ⟨q, ((hs 0) (hq 0).2).1.1.1, mem_iInter.mpr fun n => ((hs n) (hq n).2).1.2⟩

end OMA.X_mo_290315

open Filter Set MeasureTheory Metric TopologicalSpace
open scoped Topology ENNReal NNReal

namespace OMA.X_mo_290315

def goodPairs (K : Set ℝ) : Set (ProbabilityMeasure ℝ × ℝ) :=
  {p | (1 / 2 : ℝ≥0∞) ≤ (p.1 : Measure ℝ) (shiftSet K p.2)}

def probaProj {K : Set ℝ} (p : goodPairs K) : ProbabilityMeasure ℝ := p.val.1

theorem boost_mass_strict {μ : ProbabilityMeasure ℝ} {K : Set ℝ} (hK : MeasurableSet K)
    {z : ℝ} (hz : z ∈ K) {w : ℝ≥0∞} (hw : w ≤ 1) (hw' : 0 < w)
    (h : (1 / 2 : ℝ≥0∞) ≤ (μ : Measure ℝ) K) :
    (1 / 2 : ℝ≥0∞) < (boost μ z w hw : Measure ℝ) K := by
  have h1 : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h2 : (μ : Measure ℝ) K ≠ ∞ := measure_ne_top _ _
  have h3 : w ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hw
  have h4 : 1 - w ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have h5 : (1 - w) * (μ : Measure ℝ) K ≠ ∞ := ENNReal.mul_ne_top h4 h2
  have hh : (boost μ z w hw : Measure ℝ) K = (1 - w) * (μ : Measure ℝ) K + w := by
    simp [boost, Measure.add_apply, Measure.smul_apply, hK, hz, smul_eq_mul,
      Measure.dirac_apply' _ hK]
  rw [← ENNReal.toReal_lt_toReal h1 (measure_ne_top _ _), hh,
    ENNReal.toReal_add h5 h3, ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hw ENNReal.one_ne_top]
  have hμ := (ENNReal.toReal_le_toReal h1 h2).mpr h
  norm_num at hμ ⊢
  have hwR := (ENNReal.toReal_le_toReal h3 ENNReal.one_ne_top).mpr hw
  rw [ENNReal.toReal_one] at hwR
  have hwP := ENNReal.toReal_pos hw'.ne' h3
  nlinarith [mul_nonneg (sub_nonneg.mpr hwR) (sub_nonneg.mpr hμ)]

theorem shift_subset_closure {K D : Set ℝ} (h : K ⊆ closure D) (t : ℝ) :
    shiftSet K t ⊆ closure (shiftSet D t) := by
  rw [shiftSet_eq, shiftSet_eq]
  exact (image_mono h).trans (image_closure_subset_closure_image (continuous_id.add continuous_const))

theorem mass_window_openSubset {K : Set ℝ} (hK : IsCompact K) (hkne : K.Nonempty)
    (hkpos : localPositive K) {W : Set (goodPairs K)} (hW : IsOpen W) (hwne : W.Nonempty) :
    ∃ U : Set (ProbabilityMeasure ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ probaProj '' W := by
  classical
  obtain ⟨p,hp⟩ := hwne
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hW
  obtain ⟨U,I,hU,hμ,hI,ht,hUI⟩ := mem_nhds_prod_iff'.mp (hV.mem_nhds hp)
  let μ := p.val.1
  let t := p.val.2
  have hpt : (1 / 2 : ℝ≥0∞) ≤ (μ : Measure ℝ) (shiftSet K t) := p.2
  obtain ⟨z,hz⟩ := hkne
  have hz' : z+t ∈ shiftSet K t := by simpa [shiftSet] using hz
  obtain ⟨w,hw,hwlim⟩ := proba_strict_eps
  have hev : ∀ᶠ i in atTop, boost μ (z+t) (w i) (hw i).2.le ∈ U :=
    (boost_tendsto μ (z+t) (fun n => (hw n).2.le) hwlim) (hU.mem_nhds hμ)
  obtain ⟨i,hi⟩ := hev.exists
  let μ0 := boost μ (z+t) (w i) (hw i).2.le
  have hμ0U : μ0 ∈ U := hi
  have hμ0 := boost_mass_strict (shiftSet_measurable hK.isClosed.measurableSet t)
    hz' (hw i).2.le (hw i).1 hpt
  let D := shiftSet (densityPts K) t
  have hKD : shiftSet K t ⊆ closure D := shift_subset_closure (dense_densityPts hK.isClosed hkpos) t
  have hD : D.Nonempty := nonempty_iff_ne_empty.mpr (by
    intro he
    have := hKD hz'
    simp [he] at this)
  obtain ⟨d,hd⟩ := hD
  let hs := shiftSet_measurable hK.isClosed.measurableSet t
  have hjev : ∀ᶠ j in atTop, moveMass μ0 (shiftSet K t) hs D ⟨d,hd⟩ j ∈ U :=
    (moveMass_tendsto μ0 hs ⟨d,hd⟩ hKD) (hU.mem_nhds hμ0U)
  obtain ⟨j,hj⟩ := hjev.exists
  let μ1 := moveMass μ0 (shiftSet K t) hs D ⟨d,hd⟩ j
  have hμ1U : μ1 ∈ U := hj
  let F := SimpleFunc.approxOn id measurable_id D d hd j
  let E : Set ℝ := range F
  have hE : E.Finite := F.finite_range
  have hEm : MeasurableSet E := hE.measurableSet
  have hED : E ⊆ D := by
    rintro y ⟨x,hx⟩
    have he : F x ∈ D := SimpleFunc.approxOn_mem measurable_id hd j x
    exact hx ▸ he
  have hμ1 : (1 / 2 : ℝ≥0∞) < (μ1 : Measure ℝ) E := by
    apply hμ0.trans_le
    unfold μ1 moveMass
    rw [ProbabilityMeasure.map_apply' _ _ hEm]
    refine measure_mono fun x hx => ?_
    exact ⟨x, by simp [movePoint, F, hx]⟩
  obtain ⟨a,ha,haμ⟩ : ∃ a : ℝ≥0∞, a < 1 ∧
      (1 / 2 : ℝ≥0∞) < a * (μ1 : Measure ℝ) E := by
    by_contra! hbad
    exact (not_le_of_gt hμ1) (ENNReal.le_of_forall_lt_one_mul_le hbad)
  obtain ⟨e,he,hIincl⟩ := Metric.isOpen_iff.mp hI t ht
  have hrat : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ E,
      a < volume (K ∩ closedBall (x-t) δ) / volume (closedBall (x-t) δ) := by
    apply hE.eventually_all.mpr
    intro x hx
    have hdens : (x-t) ∈ densityPts K := hED hx
    have hh : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        a < volume (K ∩ closedBall (x-t) δ) / volume (closedBall (x-t) δ) :=
      hdens.2 (lt_mem_nhds ha)
    exact hh
  have hδev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < e := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds he)] with δ hδ hpδ
    exact ⟨hδ,hpδ⟩
  obtain ⟨δ,⟨hδ,hδe⟩,hδratio⟩ := (hδev.and hrat).exists
  let c : ℝ≥0∞ := volume (closedBall t δ)
  have hc0 : c ≠ 0 := by
    dsimp [c]
    rw [Real.volume_closedBall]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hcTop : c ≠ ∞ := (isCompact_closedBall t δ).measure_lt_top.ne
  have hi : a*c*(μ1 : Measure ℝ) E ≤
      ∫⁻ x, volume (K ∩ closedBall (x-t) δ) ∂(μ1 : Measure ℝ) := by
    rw [← setLIntegral_const, ← lintegral_indicator hEm]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      have hcx : volume (closedBall (x-t) δ) = c := by simp [c, Real.volume_closedBall]
      have h := (hδratio x hx).le
      rw [hcx] at h
      exact (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hcTop)).mp h
    · simp [indicator_of_notMem hx]
  have hi' : (1 / 2 : ℝ≥0∞)*c <
      ∫⁻ x, volume (K ∩ closedBall (x-t) δ) ∂(μ1 : Measure ℝ) := by
    apply lt_of_lt_of_le _ hi
    rw [mul_right_comm]
    simpa only [mul_comm c] using ENNReal.mul_lt_mul_right hc0 hcTop haμ
  let U' : Set (ProbabilityMeasure ℝ) := U ∩ {ν | (1 / 2 : ℝ≥0∞)*c <
        ∫⁻ x, volume (K ∩ closedBall (x-t) δ) ∂(ν : Measure ℝ)}
  have hU' : IsOpen U' := hU.inter (isOpen_lt continuous_const (continuous_windowIntegral hK t hδ))
  refine ⟨U',hU',⟨μ1,hμ1U,hi'⟩,?_⟩
  intro ν hν
  have hx : ∃ s ∈ closedBall t δ, (1 / 2 : ℝ≥0∞) < (ν : Measure ℝ) (shiftSet K s) := by
    by_contra! h
    have hm := hν.2
    change (1 / 2 : ℝ≥0∞)*c < _ at hm
    rw [average_identity hK.isClosed.measurableSet] at hm
    exact (not_le_of_gt hm) (by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' measurableSet_closedBall fun s hs => h s hs)
  obtain ⟨s,hs,hgt⟩ := hx
  let q : goodPairs K := ⟨⟨ν,s⟩,hgt.le⟩
  exact ⟨q,hUI ⟨hν.1,hIincl (mem_ball.mpr ((mem_closedBall.mp hs).trans_lt hδe))⟩,rfl⟩

theorem dense_proj_preimage {K : Set ℝ} (hK : IsCompact K) (hKn : K.Nonempty)
    (hpos : localPositive K) {U : Set (ProbabilityMeasure ℝ)} (hU : Dense U) :
    Dense (probaProj (K := K) ⁻¹' U) := by
  apply dense_iff_inter_open.mpr
  intro W hW hWn
  obtain ⟨V,hV,hVn,hWV⟩ := mass_window_openSubset hK hKn hpos hW hWn
  obtain ⟨ν,hνV,hνU⟩ := (dense_iff_inter_open.mp hU) V hV hVn
  obtain ⟨p,hp,rfl⟩ := hWV hνV
  exact ⟨p,hp,hνU⟩

theorem residual_proj_preimage {K : Set ℝ} (hK : IsCompact K) (hKn : K.Nonempty)
    (hpos : localPositive K) {U : Set (ProbabilityMeasure ℝ)} (hU : U ∈ residual _) :
    probaProj (K := K) ⁻¹' U ∈ residual _ := by
  obtain ⟨S,hSo,hSd,hSc,hSU⟩ := mem_residual_iff.mp hU
  rw [mem_residual_iff]
  refine ⟨(fun T => probaProj (K := K) ⁻¹' T) '' S, ?_, ?_, hSc.image _, ?_⟩
  · rintro _ ⟨T,hT,rfl⟩
    exact (hSo T hT).preimage (continuous_fst.comp continuous_subtype_val)
  · rintro _ ⟨T,hT,rfl⟩
    exact dense_proj_preimage hK hKn hpos (hSd T hT)
  · intro p hp
    exact hSU (mem_sInter.mpr fun T hT => (mem_sInter.mp hp) _ ⟨T,hT,rfl⟩)

theorem open_goodPairsDense {K G U : Set ℝ} (hK : IsCompact K) (hKG : K ⊆ closure G)
    (hGK : G ⊆ K) (hGU : G ⊆ U) (ho : IsOpen U) :
    Dense {p : goodPairs K | (1 / 4 : ℝ≥0∞) < (p.val.1 : Measure ℝ) (shiftSet U p.val.2)} := by
  intro p
  let μ := p.val.1
  let t := p.val.2
  let D := shiftSet G t
  have hpt : (1 / 2 : ℝ≥0∞) ≤ (μ : Measure ℝ) (shiftSet K t) := p.2
  have hKD : shiftSet K t ⊆ closure D := shift_subset_closure hKG t
  have hD : D.Nonempty := nonempty_iff_ne_empty.mpr (by
    intro he
    have hsub := hKD.trans (by simp [he] : closure D ⊆ ∅)
    rw [subset_empty_iff.mp hsub, measure_empty] at hpt
    norm_num at hpt)
  obtain ⟨d,hd⟩ := hD
  let hKm := shiftSet_measurable hK.isClosed.measurableSet t
  let ν (n : ℕ) : ProbabilityMeasure ℝ := moveMass μ (shiftSet K t) hKm D ⟨d,hd⟩ n
  let q (n : ℕ) : goodPairs K :=
    ⟨⟨ν n,t⟩,hpt.trans (moveMass_lower μ hKm ⟨d,hd⟩ (fun x hx => show x-t ∈ K from hGK (show x-t ∈ G from hx)) hKm n)⟩
  have ht : Tendsto q atTop (𝓝 p) :=
    tendsto_subtype_rng.mpr ((moveMass_tendsto μ hKm ⟨d,hd⟩ hKD).prodMk_nhds tendsto_const_nhds)
  apply mem_closure_of_tendsto ht
  exact Eventually.of_forall fun n =>
    (show (1 / 4 : ℝ≥0∞) < 1 / 2 by norm_num).trans_le
      (hpt.trans (moveMass_lower μ hKm ⟨d,hd⟩ (fun x hx => show x-t ∈ U from hGU (show x-t ∈ G from hx))
        (shiftSet_measurable ho.measurableSet t) n))

theorem positiveClosure_not_genHaarNull {K G A : Set ℝ} (hK : IsCompact K)
    (hKn : K.Nonempty) (hKpos : localPositive K) (hd : K ⊆ closure G)
    (hGK : G ⊆ K) (hGA : G ⊆ A) (hG : IsGδ G) : ¬ OMA.S_mo_290315.GenHaarNull A := by
  intro htest
  haveI : BaireSpace (goodPairs K) := baire_closed_probaProd (jointMassClosed hK.isClosed _)
  haveI : Nonempty (goodPairs K) := by
    obtain ⟨z,hz⟩ := hKn
    refine ⟨⟨⟨diracProba z,0⟩,?_⟩⟩
    change (1/2 : ℝ≥0∞) ≤ Measure.dirac z (shiftSet K 0)
    have h : z ∈ shiftSet K 0 := by simpa [shiftSet] using hz
    rw [Measure.dirac_apply' _ (shiftSet_measurable hK.isClosed.measurableSet _), indicator_of_mem h]
    norm_num
  obtain ⟨U,hU,hGU⟩ := hG.eq_iInter_nat
  let U' (n : ℕ) : Set ℝ := ⋂ i ∈ Iic n, U i
  have ho (n : ℕ) : IsOpen (U' n) := (finite_Iic n).isOpen_biInter (fun i _ => hU i)
  have ha : Antitone U' := fun a b hab x hx =>
    mem_iInter₂.mpr fun i hi => mem_iInter₂.mp hx i (hi.trans hab)
  have he : G = ⋂ n, U' n := by
    rw [hGU]
    ext x
    simp only [U', mem_iInter, mem_Iic]
    exact ⟨fun h _ i _ => h i, fun h i => h i i le_rfl⟩
  let B (n : ℕ) : Set (goodPairs K) :=
    {p | (1 / 4 : ℝ≥0∞) < (p.val.1 : Measure ℝ) (shiftSet (U' n) p.val.2)}
  have hBo (n : ℕ) : IsOpen (B n) :=
    (jointMassOpen (ho n) _).preimage continuous_subtype_val
  have hBd (n : ℕ) : Dense (B n) :=
    open_goodPairsDense hK hd hGK (he ▸ iInter_subset U' n) (ho n)
  have hres : (⋂ n, B n) ∈ residual (goodPairs K) := by
    exact countable_iInter_mem.mpr fun n => mem_residual.mpr
      ⟨B n, Subset.rfl, (hBo n).isGδ, hBd n⟩
  have htres : probaProj (K := K) ⁻¹' OMA.S_mo_290315.testMeasures A ∈ residual _ :=
    residual_proj_preimage hK hKn hKpos htest
  obtain ⟨p,hpm,hptest⟩ := (dense_of_mem_residual (inter_mem hres htres)).nonempty
  let μ : Measure ℝ := p.val.1
  let t := p.val.2
  have hA0 : μ (shiftSet A t) = 0 := by
    rw [shiftSet_eq]
    exact hptest t
  have hG0 : μ (shiftSet G t) = 0 :=
    measure_mono_null (fun x hx => show x-t ∈ A from hGA (show x-t ∈ G from hx)) hA0
  have hdecl : Antitone (fun n => shiftSet (U' n) t) := fun _ _ h x hx => ha h hx
  have hGG : (⋂ n, shiftSet (U' n) t) = shiftSet G t := by
    ext x
    rw [he]
    simp only [shiftSet, mem_iInter, mem_ofPred_eq]
  rw [← hGG, hdecl.measure_iInter (fun n => (shiftSet_measurable (ho n).measurableSet t).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩] at hG0
  have hh : (1 / 4 : ℝ≥0∞) ≤ ⨅ n, μ (shiftSet (U' n) t) :=
    le_iInf fun n => (show p ∈ B n from mem_iInter.mp hpm n).le
  rw [hG0] at hh
  norm_num at hh

end OMA.X_mo_290315

open Filter Set MeasureTheory Metric TopologicalSpace PiNat
open scoped Topology ENNReal NNReal

namespace OMA.X_mo_290315

def compactNullCovered (A : Set ℝ) : Prop :=
  ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ volume (K n) = 0) ∧ A ⊆ ⋃ n, K n

theorem compactNullCovered.mono {A B : Set ℝ} (h : compactNullCovered B) (hs : A ⊆ B) :
    compactNullCovered A := by
  obtain ⟨K,hK,hb⟩ := h
  exact ⟨K,hK,hs.trans hb⟩

theorem compactNullCovered_compact {K : Set ℝ} (hc : IsCompact K) (hn : volume K = 0) :
    compactNullCovered K :=
  ⟨fun _ => K, fun _ => ⟨hc,hn⟩, subset_iUnion (fun _ : ℕ => K) 0⟩

theorem compactNullCovered_countable {ι : Type*} [Countable ι] {A : ι → Set ℝ}
    (hA : ∀ i, compactNullCovered (A i)) : compactNullCovered (⋃ i, A i) := by
  classical
  choose K hK hcover using hA
  letI : Encodable (ι × ℕ) := Encodable.ofCountable _
  let e : ι × ℕ ↪ ℕ := Encodable.encode' _
  let F (n : ℕ) : Set ℝ :=
    if h : ∃ p, e p = n then K h.choose.1 h.choose.2 else ∅
  have hf (i : ι) (j : ℕ) : F (e (i,j)) = K i j := by
    have he : ∃ p, e p = e (i,j) := ⟨(i,j),rfl⟩
    change (if h : ∃ p, e p = e (i,j) then K h.choose.1 h.choose.2 else ∅) = _
    rw [dif_pos he, e.injective he.choose_spec]
  refine ⟨F,fun n => ?_,?_⟩
  · dsimp [F]
    split_ifs with h
    · exact hK h.choose.1 h.choose.2
    · exact ⟨isCompact_empty, measure_empty⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover i hi)
    exact mem_iUnion.mpr ⟨e (i,j), by rwa [hf]⟩

theorem prune_image {A : Set ℝ} (hA : AnalyticSet A) (hn : ¬ compactNullCovered A) :
    ∃ (X : Type) (m : MetricSpace X) (_ : @CompleteSpace X m.toUniformSpace)
      (f : X → ℝ), @Continuous X ℝ m.toUniformSpace.toTopologicalSpace _ f ∧
      range f ⊆ A ∧ Nonempty X ∧
      ∀ (U : Set X), @IsOpen X m.toUniformSpace.toTopologicalSpace U →
        U.Nonempty → ¬ compactNullCovered (f '' U) := by
  classical
  obtain ⟨X,t,pol,f,hf,hr⟩ := analyticSet_iff_exists_polishSpace_range.mp hA
  letI : TopologicalSpace X := t
  letI : PolishSpace X := pol
  letI := upgradeIsCompletelyMetrizable X
  let C : Set (Set X) := {U | IsOpen U ∧ compactNullCovered (f '' U)}
  let B := ⋃₀ C
  have hbO : IsOpen B := isOpen_sUnion fun U hU => hU.1
  have hbCov : compactNullCovered (f '' B) := by
    obtain ⟨D,hDc,hDC,hD⟩ := isOpen_sUnion_countable C (fun U hU => hU.1)
    rw [show B = ⋃₀ D from hD.symm, sUnion_eq_iUnion, image_iUnion]
    haveI : Countable D := hDc.to_subtype
    exact compactNullCovered_countable fun U => (hDC U.2).2
  let Y := Bᶜ
  have hyC : IsClosed Y := hbO.isClosed_compl
  letI : CompleteSpace Y := hyC.completeSpace_coe
  have hY : Nonempty Y := by
    by_contra! ht
    have hBX : B = univ := eq_univ_of_forall fun x => by
      by_contra hx
      exact ht.false ⟨x,hx⟩
    rw [hBX, image_univ, hr] at hbCov
    exact hn hbCov
  refine ⟨Y,inferInstance,inferInstance,f ∘ Subtype.val,hf.comp continuous_subtype_val,
    ?_,hY,?_⟩
  · rw [← hr]
    rintro y ⟨x,rfl⟩
    exact mem_range_self x.val
  · intro U hU hUn hcov
    obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
    have hsub : f '' V ⊆ f '' B ∪ (f ∘ (Subtype.val : Y → X)) '' (Subtype.val ⁻¹' V) := by
      rintro y ⟨x,hx,rfl⟩
      by_cases h : x ∈ B
      · exact Or.inl ⟨x,h,rfl⟩
      · exact Or.inr ⟨⟨x,h⟩,hx,rfl⟩
    have hUC : compactNullCovered (f '' V) := by
      apply compactNullCovered.mono _ hsub
      let B' := (f ∘ (Subtype.val : Y → X)) '' (Subtype.val ⁻¹' V)
      let J (b : Bool) := if b then f '' B else B'
      have hj (b : Bool) : compactNullCovered (J b) := by
        cases b
        · exact hcov
        · exact hbCov
      apply (compactNullCovered_countable hj).mono
      intro x hx
      rcases hx with hx | hx
      · exact mem_iUnion.mpr ⟨true, hx⟩
      · exact mem_iUnion.mpr ⟨false, hx⟩
    obtain ⟨⟨x,hy⟩,hx⟩ := hUn
    exact hy (mem_sUnion.mpr ⟨V,⟨hV,hUC⟩,hx⟩)

theorem ball_pair_dist {X : Type*} [MetricSpace X] {x a b : X} {r : ℝ}
    (ha : a ∈ ball x r) (hb : b ∈ ball x r) : dist a b ≤ 2 * r := by
  have h := dist_triangle_right a b x
  linarith [mem_ball.mp ha, mem_ball.mp hb]

structure DenseNode {X : Type*} [MetricSpace X] (f : X → ℝ) (n : ℕ) where
  dom : Set X
  ran : Set ℝ
  dom_open : IsOpen dom
  ran_open : IsOpen ran
  dom_ne : dom.Nonempty
  maps : MapsTo f dom ran
  small_dom : ∀ x ∈ dom, ∀ y ∈ dom, dist x y ≤ 1 / (n+1 : ℝ)
  small_ran : ∀ x ∈ ran, ∀ y ∈ ran, dist x y ≤ 1 / (n+1 : ℝ)

theorem little_window {X : Type*} [MetricSpace X] {f : X → ℝ} (hf : Continuous f)
    (hlocal : ∀ U : Set X, IsOpen U → U.Nonempty → ¬ compactNullCovered (f '' U))
    {n : ℕ} (N : DenseNode f n) :
    ∃ K : Set ℝ, IsCompact K ∧ 0 < volume K ∧ K ⊆ N.ran ∧
      K ⊆ closure ((f '' N.dom) \ K) := by
  classical
  obtain ⟨a,ha⟩ := N.dom_ne
  obtain ⟨r,hr,hrsub⟩ := Metric.isOpen_iff.mp N.ran_open (f a) (N.maps ha)
  let D := N.dom ∩ f ⁻¹' (ball (f a) (r/2))
  let P := closure (f '' D)
  have hDo : IsOpen D := N.dom_open.inter (isOpen_ball.preimage hf)
  have hDn : D.Nonempty := ⟨a,ha,mem_ball_self (by positivity)⟩
  have hP : P ⊆ closedBall (f a) (r/2) :=
    isClosed_closedBall.closure_subset_iff.mpr (ball_subset_closedBall.trans'
      (image_subset_iff.mpr inter_subset_right))
  have hPco : IsCompact P := (isCompact_closedBall (f a) (r/2)).of_isClosed_subset isClosed_closure hP
  have hPpos : 0 < volume P := by
    by_contra! h
    exact hlocal D hDo hDn ((compactNullCovered_compact hPco (le_zero_iff.mp h)).mono subset_closure)
  let S := f '' N.dom
  haveI : Nonempty S := ⟨⟨f a,⟨a,ha,rfl⟩⟩⟩
  let Z : Set ℝ := range (fun j => (denseSeq S j : ℝ))
  have hzsub : S ⊆ closure Z := by
    intro x hx
    have h := (denseRange_denseSeq S) ⟨x,hx⟩
    have h' := image_closure_subset_closure_image (continuous_subtype_val : Continuous (Subtype.val : S → ℝ))
      (show x ∈ Subtype.val '' closure (range (denseSeq S)) from ⟨⟨x,hx⟩,h,rfl⟩)
    simpa only [← range_comp, Function.comp_def, Z] using h'
  obtain ⟨O,hZO,hOo,hOv⟩ := Z.exists_isOpen_lt_of_lt (volume P) (by
    have hz0 : volume Z = 0 := (countable_range _).measure_zero _
    rw [hz0]
    exact hPpos)
  let K := P \ O
  have hKco : IsCompact K := hPco.diff hOo
  have hKpos : 0 < volume K := by
    by_contra! h
    have he : P ⊆ K ∪ O := by
      intro x hx
      by_cases hxo : x ∈ O
      · exact Or.inr hxo
      · exact Or.inl ⟨hx,hxo⟩
    have hle := (measure_mono he).trans (measure_union_le K O (μ := volume))
    rw [le_zero_iff.mp h,zero_add] at hle
    exact not_le_of_gt hOv hle
  refine ⟨K,hKco,hKpos,(sdiff_subset.trans hP).trans ?_,?_⟩
  · exact (closedBall_subset_ball (by linarith)).trans hrsub
  · intro x hx
    have hS : P ⊆ closure S := closure_mono (image_mono inter_subset_left)
    apply Metric.mem_closure_iff.mpr
    intro e he
    obtain ⟨z,hz,hzx⟩ := Metric.mem_closure_iff.mp
      ((isClosed_closure.closure_subset_iff.mpr hzsub) (hS hx.1)) (e/2) (by positivity)
    have hzO := hZO hz
    have hzS : z ∈ S := by
      obtain ⟨j,rfl⟩ := hz
      exact (denseSeq S j).2
    exact ⟨z, ⟨hzS, fun hzK => hzK.2 hzO⟩, by linarith⟩

structure ChildrenState (K : Set ℝ) where
  allowed : Set ℝ
  open_allowed : IsOpen allowed
  keep : K ⊆ allowed

theorem smallChild {X : Type*} [MetricSpace X] {f : X → ℝ} (hf : Continuous f)
    {n : ℕ} (N : DenseNode f n) {K : Set ℝ} (hKclosed : IsClosed K) (hK : K ⊆ N.ran)
    (hlim : K ⊆ closure ((f '' N.dom) \ K))
    (W : ChildrenState K) (z : K) {e : ℝ} (he : 0 < e) :
    ∃ M : DenseNode f (n+1), closure M.dom ⊆ N.dom ∧
      closure M.ran ⊆ W.allowed ∩ N.ran ∩ ball (z : ℝ) e ∧
      Disjoint (closure M.ran) K := by
  let V := W.allowed ∩ N.ran ∩ ball (z : ℝ) e
  have hVo : IsOpen V := (W.open_allowed.inter N.ran_open).inter isOpen_ball
  have hz : (z : ℝ) ∈ V := ⟨⟨W.keep z.2,hK z.2⟩,mem_ball_self he⟩
  obtain ⟨b,hbV,hb⟩ := (mem_closure_iff_nhds.mp (hlim z.2)) V (hVo.mem_nhds hz)
  obtain ⟨a,ha,rfl⟩ := hb.1
  have hfd : f a ∉ K := hb.2
  obtain ⟨r,hr,hrsub⟩ := Metric.isOpen_iff.mp (hVo.inter hKclosed.isOpen_compl) (f a) ⟨hbV,hfd⟩
  let ρ : ℝ := min (r/2) (1 / (2*(n+2 : ℝ)))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρr : ρ < r := (min_le_left ..).trans_lt (by linarith)
  let B := ball (f a) ρ
  have hB : closure B ⊆ V ∩ Kᶜ :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball hρr).trans hrsub)
  obtain ⟨s,hs,hssub⟩ := Metric.isOpen_iff.mp
    (N.dom_open.inter (isOpen_ball.preimage hf)) a ⟨ha,mem_ball_self hρ⟩
  let σ : ℝ := min (s/2) (1 / (2*(n+2 : ℝ)))
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  have hσs : σ < s := (min_le_left ..).trans_lt (by linarith)
  have hD : closedBall a σ ⊆ N.dom ∩ f ⁻¹' B := (closedBall_subset_ball hσs).trans hssub
  let M : DenseNode f (n+1) :=
    ⟨ball a σ,B,isOpen_ball,isOpen_ball,⟨a,mem_ball_self hσ⟩,
      fun x hx => (hD (ball_subset_closedBall hx)).2,
      fun x hx y hy => (ball_pair_dist hx hy).trans (by
        calc
          2*σ ≤ 2*(1 / (2*(n+2 : ℝ))) := by
            exact mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)
          _ = _ := by
            push_cast
            field_simp
            <;> ring),
      fun x hx y hy => (ball_pair_dist hx hy).trans (by
        calc
          2*ρ ≤ 2*(1 / (2*(n+2 : ℝ))) := by
            exact mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)
          _ = _ := by
            push_cast
            field_simp
            <;> ring)⟩
  refine ⟨M, closure_ball_subset_closedBall.trans (hD.trans inter_subset_left),
    hB.trans inter_subset_left, disjoint_left.mpr ?_⟩
  intro x hx
  exact (hB hx).2

end OMA.X_mo_290315

open Filter Set MeasureTheory Metric TopologicalSpace PiNat
open scoped Topology ENNReal NNReal

namespace OMA.X_mo_290315

theorem makeChildren {X : Type*} [MetricSpace X] {f : X → ℝ} (hf : Continuous f)
    (hlocal : ∀ U : Set X, IsOpen U → U.Nonempty → ¬ compactNullCovered (f '' U))
    {n : ℕ} (N : DenseNode f n) :
    ∃ ch : ℕ → DenseNode f (n+1),
      (∀ i, closure (ch i).dom ⊆ N.dom ∧ closure (ch i).ran ⊆ N.ran) ∧
      Pairwise (fun i j => Disjoint (ch i).ran (ch j).ran) ∧
      ∃ K : Set ℝ, 0 < volume K ∧ K ⊆ N.ran ∧
        ∀ S : Set ℝ, (∀ i, (S ∩ (ch i).ran).Nonempty) → K ⊆ closure S := by
  classical
  obtain ⟨K,hK,hKv,hKr,hKlim⟩ := little_window hf hlocal N
  haveI : Nonempty K :=
    ⟨⟨(nonempty_iff_ne_empty.mpr fun he => by simp [he] at hKv).some,
      (nonempty_iff_ne_empty.mpr fun he => by simp [he] at hKv).some_mem⟩⟩
  let z (i : ℕ) : K := denseSeq K (Nat.unpair i).1
  let ε (i : ℕ) : ℝ := 1 / ((Nat.unpair i).2+1 : ℝ)
  have hε (i : ℕ) : 0 < ε i := by dsimp [ε]; positivity
  have pick (i : ℕ) (W : ChildrenState K) :
      ∃ M : DenseNode f (n+1), closure M.dom ⊆ N.dom ∧
        closure M.ran ⊆ W.allowed ∩ N.ran ∩ ball (z i : ℝ) (ε i) ∧
        Disjoint (closure M.ran) K :=
    smallChild hf N hK.isClosed hKr hKlim W (z i) (hε i)
  let next (i : ℕ) (W : ChildrenState K) : ChildrenState K :=
    ⟨W.allowed \ closure ((pick i W).choose.ran),
      W.open_allowed.sdiff isClosed_closure,
      fun x hx => ⟨W.keep hx, fun hm => (disjoint_left.mp (pick i W).choose_spec.2.2) hm hx⟩⟩
  let st : ℕ → ChildrenState K := Nat.rec ⟨univ,isOpen_univ,subset_univ _⟩ next
  let ch (i : ℕ) := (pick i (st i)).choose
  have chSpec (i : ℕ) : closure (ch i).dom ⊆ N.dom ∧
      closure (ch i).ran ⊆ (st i).allowed ∩ N.ran ∩ ball (z i : ℝ) (ε i) ∧
      Disjoint (closure (ch i).ran) K := (pick i (st i)).choose_spec
  have stDec : Antitone (fun i => (st i).allowed) :=
    antitone_nat_of_succ_le fun i => sdiff_subset
  have hh {i j : ℕ} (hij : i < j) : Disjoint (ch i).ran (ch j).ran := by
    rw [disjoint_left]
    intro x hi hj
    have hmem := stDec (Nat.succ_le_of_lt hij) ((chSpec j).2.1 (subset_closure hj)).1.1
    exact hmem.2 (subset_closure hi)
  refine ⟨ch,fun i => ⟨(chSpec i).1,(chSpec i).2.1.trans
    (inter_subset_left.trans inter_subset_right)⟩,?_,K,hKv,hKr,?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hh h
    · exact (hh h).symm
  · intro S hS x hx
    rw [Metric.mem_closure_iff]
    intro d hd
    obtain ⟨a,ha⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq K) ⟨x,hx⟩
      (d/2) (by positivity)
    change dist x (denseSeq K a : ℝ) < d/2 at ha
    obtain ⟨b,hb⟩ := exists_nat_one_div_lt (show 0 < d/2 by positivity)
    let j := Nat.pair a b
    have hjz : dist (z j : ℝ) x < d/2 := by
      change dist (denseSeq K (Nat.unpair j).1 : ℝ) x < d/2
      simpa [j, dist_comm] using ha
    have hjε : ε j < d/2 := by simpa [ε,j] using hb
    obtain ⟨y,hyS,hy⟩ := hS j
    refine ⟨y,hyS,?_⟩
    have h := mem_ball.mp ((chSpec j).2.1 (subset_closure hy)).2
    linarith [dist_triangle y (z j) x, dist_comm x y]

theorem exists_res_list (l : List ℕ) : ∃ k : ℕ → ℕ, res k l.length = l := by
  induction l with
  | nil => exact ⟨fun _ => 0, rfl⟩
  | cons a l ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨Function.update k l.length a,?_⟩
      simp only [List.length_cons, res_succ, Function.update_self, List.cons.injEq, true_and]
      calc
        res (Function.update k l.length a) l.length = res k l.length :=
          res_eq_res.mpr fun _ hi => Function.update_of_ne hi.ne _ _
        _ = l := hk

theorem small_dist_eventually :
    Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (n+1 : ℝ))) atTop (𝓝 0) := by
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [ENNReal.ofReal_zero] at h
  convert h using 1
  ext n
  simp [Function.comp_def, div_eq_mul_inv]

noncomputable def buildTree {X : Type*} [MetricSpace X] {f : X → ℝ}
    (hf : Continuous f)
    (hlocal : ∀ U : Set X, IsOpen U → U.Nonempty → ¬ compactNullCovered (f '' U))
    (root : DenseNode f 0) (l : List ℕ) : DenseNode f l.length :=
  List.rec (motive := fun l => DenseNode f l.length) root
    (fun a _ parent => (makeChildren hf hlocal parent).choose a) l

theorem extract_positiveClosure {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → ℝ} (hf : Continuous f)
    (hlocal : ∀ U : Set X, IsOpen U → U.Nonempty → ¬ compactNullCovered (f '' U)) :
    ∃ G : Set ℝ, IsGδ G ∧ G.Nonempty ∧ G ⊆ range f ∧
      IsCompact (closure G) ∧ localPositive (closure G) := by
  classical
  let x₀ : X := Classical.choice inferInstance
  let V₀ := ball (f x₀) (1/3)
  let U₀ := ball x₀ (1/3) ∩ f ⁻¹' V₀
  let root : DenseNode f 0 :=
    ⟨U₀,V₀,isOpen_ball.inter (isOpen_ball.preimage hf),isOpen_ball,
      ⟨x₀,mem_ball_self (by norm_num),mem_ball_self (by norm_num)⟩,
      fun _ h => h.2,
      fun x hx y hy => (ball_pair_dist hx.1 hy.1).trans (by norm_num),
      fun x hx y hy => (ball_pair_dist hx hy).trans (by norm_num)⟩
  let N := buildTree hf hlocal root
  let P (l : List ℕ) := (N l).dom
  let R (l : List ℕ) := (N l).ran
  have chSpec (l : List ℕ) := (makeChildren hf hlocal (N l)).choose_spec
  have hP : CantorScheme.ClosureAntitone P := fun l a => ((chSpec l).1 a).1
  have hR : CantorScheme.ClosureAntitone R := fun l a => ((chSpec l).1 a).2
  have hRd : CantorScheme.Disjoint R := fun l => (chSpec l).2.1
  have hDia : CantorScheme.VanishingDiam P := by
    intro k
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨m,hm⟩ := ENNReal.tendsto_atTop_zero.mp small_dist_eventually ε hε
    refine ⟨m, fun n hn => le_trans ?_ (hm n hn)⟩
    simpa only [res_length] using ediam_le_of_forall_dist_le (N (res k n)).small_dom
  let limitPoint (k : ℕ → ℕ) : X :=
    (CantorScheme.inducedMap P).2
      ⟨k, by rw [hP.map_of_vanishingDiam hDia (fun l => (N l).dom_ne)]; trivial⟩
  have hlimit (k : ℕ → ℕ) (n : ℕ) : limitPoint k ∈ P (res k n) :=
    CantorScheme.map_mem _ n
  let G : Set ℝ := ⋂ n : ℕ, ⋃ l : {l : List ℕ // l.length = n}, R l.val
  have hGδ : IsGδ G := IsGδ.iInter fun n =>
    (isOpen_iUnion fun l : {l : List ℕ // l.length = n} => (N l.val).ran_open).isGδ
  have hbranch (k : ℕ → ℕ) : f (limitPoint k) ∈ G := by
    refine mem_iInter.mpr fun n => mem_iUnion.mpr ⟨⟨res k n, res_length k n⟩,?_⟩
    exact (N (res k n)).maps (hlimit k n)
  have hGne : G.Nonempty := ⟨_,hbranch (fun _ => 0)⟩
  have unique_cell : ∀ {l m : List ℕ} {x : ℝ}, l.length = m.length →
      x ∈ R l → x ∈ R m → l = m := by
    intro l
    induction l with
    | nil =>
        intro m x h _ _
        exact List.length_eq_zero_iff.mp h.symm |>.symm
    | cons a l ih =>
        intro m x hm h1 h2
        cases m with
        | nil => simp at hm
        | cons b m =>
            have he := ih (by simpa using hm) (hR.antitone l a h1) (hR.antitone m b h2)
            subst m
            by_cases h : a = b
            · subst b
              rfl
            · exact ((disjoint_left.mp (hRd l h)) h1 h2).elim
  have hGf : G ⊆ range f := by
    intro y hy
    have hloc (n : ℕ) : ∃ l : List ℕ, l.length = n ∧ y ∈ R l := by
      obtain ⟨l,hl⟩ := mem_iUnion.mp (mem_iInter.mp hy n)
      exact ⟨l,l.2,hl⟩
    choose l hln hly using hloc
    have step (n : ℕ) : ∃ a, l (n+1) = a :: l n := by
      cases h : l (n+1) with
      | nil =>
          have := hln (n+1)
          rw [h] at this
          simp at this
      | cons a b =>
          have hb : y ∈ R (a :: b) := h ▸ hly (n+1)
          have hl := hln (n+1)
          rw [h, List.length_cons] at hl
          have e : b = l n := unique_cell
            ((Nat.succ.inj hl).trans (hln n).symm) (hR.antitone b a hb) (hly n)
          exact ⟨a,by simp [e]⟩
    choose k hk using step
    have hres (n : ℕ) : res k n = l n := by
      induction n with
      | zero => exact (List.length_eq_zero_iff.mp (hln 0)).symm
      | succ n ih => rw [res_succ, ih, ← hk]
    refine ⟨limitPoint k,?_⟩
    by_contra hne
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    have hw := (N (res k n)).small_ran _ ((N (res k n)).maps (hlimit k n)) _
      (by rw [hres]; exact hly n)
    rw [res_length] at hw
    exact not_lt_of_ge hw hn
  have hG₀ : G ⊆ V₀ := by
    intro y hy
    obtain ⟨l,hl⟩ := mem_iUnion.mp (mem_iInter.mp hy 0)
    have h : l.val = [] := List.length_eq_zero_iff.mp l.2
    have he : R [] = V₀ := rfl
    rwa [h, he] at hl
  have hGc : IsCompact (closure G) := (isCompact_closedBall (f x₀) (1/3)).of_isClosed_subset
    isClosed_closure (isClosed_closedBall.closure_subset_iff.mpr (hG₀.trans ball_subset_closedBall))
  have node_hit (l : List ℕ) : (G ∩ R l).Nonempty := by
    obtain ⟨k,hk⟩ := exists_res_list l
    exact ⟨f (limitPoint k),hbranch k,hk ▸ (N (res k l.length)).maps (hlimit k l.length)⟩
  refine ⟨G,hGδ,hGne,hGf,hGc,?_⟩
  intro x hx r hr
  obtain ⟨y,hy,hyx⟩ := Metric.mem_closure_iff.mp hx (r/2) (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < r/2 by positivity)
  obtain ⟨l,hl⟩ := mem_iUnion.mp (mem_iInter.mp hy n)
  have hRsub : R l.val ⊆ ball x r := by
    intro z hz
    apply mem_ball.mpr
    have hh := (N l.val).small_ran z hz y hl
    rw [l.2] at hh
    linarith [dist_triangle z y x, dist_comm x y]
  obtain ⟨K,hKv,hKr,hKs⟩ := (chSpec l.val).2.2
  have hKG : K ⊆ closure G := hKs G
    (fun i => node_hit (i::l.val))
  exact hKv.trans_le (measure_mono fun z hz => ⟨hKG hz,hRsub (hKr hz)⟩)

theorem analytic_positiveClosure {A : Set ℝ} (hA : AnalyticSet A)
    (hn : ¬ compactNullCovered A) :
    ∃ G : Set ℝ, IsGδ G ∧ G.Nonempty ∧ G ⊆ A ∧
      IsCompact (closure G) ∧ localPositive (closure G) := by
  obtain ⟨X,m,hm,f,hf,hr,hn,hl⟩ := prune_image hA hn
  letI : MetricSpace X := m
  letI : CompleteSpace X := hm
  letI : Nonempty X := hn
  obtain ⟨G,hG,hGn,hGr,hGc,hGp⟩ := extract_positiveClosure hf hl
  exact ⟨G,hG,hGn,hGr.trans hr,hGc,hGp⟩

end OMA.X_mo_290315

open Filter Set MeasureTheory Metric TopologicalSpace
open scoped Topology ENNReal NNReal

namespace OMA.X_mo_290315

theorem fat_meagre_support :
    ∃ K : Set ℝ, IsCompact K ∧ IsMeagre K ∧ K.Nonempty ∧ localPositive K := by
  let Q := range (fun q : ℚ => (q : ℝ))
  have hQ0 : volume Q = 0 := (countable_range _).measure_zero _
  obtain ⟨O,hQO,hOo,hOv⟩ := Q.exists_isOpen_lt_of_lt (1 : ℝ≥0∞) (by rw [hQ0]; norm_num)
  have hOd : Dense O := Rat.denseRange_cast.mono hQO
  let J := Icc (0 : ℝ) 1
  let P := J \ O
  have hPco : IsCompact P := isCompact_Icc.diff hOo
  have hJv : volume J = 1 := by simp [J, Real.volume_Icc]
  have hPv : 0 < volume P := by
    by_contra! h
    have he : J ⊆ P ∪ O := by
      intro x hx
      by_cases ho : x ∈ O
      · exact Or.inr ho
      · exact Or.inl ⟨hx,ho⟩
    have hle := (measure_mono he).trans (measure_union_le P O (μ := volume))
    rw [hJv,le_zero_iff.mp h,zero_add] at hle
    exact not_le_of_gt hOv hle
  let ν := volume.restrict P
  let K := ν.support
  have hKs : K ⊆ P := by
    exact (Measure.support_restrict_subset (μ := volume) (s := P)).trans
      (inter_subset_left.trans hPco.isClosed.closure_eq.subset)
  have hKco : IsCompact K := hPco.of_isClosed_subset Measure.isClosed_support hKs
  have hKm : IsMeagre K := by
    have hOm : IsMeagre Oᶜ := by
      rw [IsMeagre, compl_compl]
      exact residual_of_dense_open hOo hOd
    exact hOm.mono (hKs.trans (sdiff_subset_compl J O))
  have hKn : K.Nonempty := by
    apply Measure.nonempty_support
    intro h
    have hνP : ν univ = volume P := Measure.restrict_apply_univ P
    simp only [h, Measure.coe_zero, Pi.zero_apply] at hνP
    exact hPv.ne' hνP.symm
  refine ⟨K,hKco,hKm,hKn,?_⟩
  intro x hx r hr
  have hb := (Measure.mem_support_iff_forall x).mp hx (ball x r) (ball_mem_nhds _ hr)
  have he : ν (ball x r) = ν (ball x r ∩ K) := by
    apply measure_congr
    filter_upwards [Measure.support_mem_ae (μ := ν)] with z hz
    exact propext ⟨fun h => ⟨h,hz⟩, And.left⟩
  rw [he, Measure.restrict_apply (measurableSet_ball.inter hKco.isClosed.measurableSet),
    inter_eq_self_of_subset_left (inter_subset_right.trans hKs), inter_comm] at hb
  exact hb

theorem null_dense_in_compact {K : Set ℝ} (hK : IsCompact K) (hKn : K.Nonempty) :
    ∃ G : Set ℝ, IsGδ G ∧ G ⊆ K ∧ K ⊆ closure G ∧ volume G = 0 := by
  haveI : Nonempty K := hKn.to_subtype
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Z := range (fun n => (denseSeq K n : ℝ))
  have hZ0 : volume Z = 0 := (countable_range _).measure_zero _
  obtain ⟨a,ha,hal⟩ := proba_strict_eps
  have h (n : ℕ) : ∃ U : Set ℝ, Z ⊆ U ∧ IsOpen U ∧ volume U < a n :=
    Z.exists_isOpen_lt_of_lt (a n) (by rw [hZ0]; exact (ha n).1)
  choose U hZU hUo hUV using h
  let G := K ∩ ⋂ n, U n
  refine ⟨G,hK.isClosed.isGδ.inter (IsGδ.iInter fun n => (hUo n).isGδ),
    inter_subset_left,?_,?_⟩
  · let S : Set K := ⋂ n, Subtype.val ⁻¹' U n
    have hd (n : ℕ) : Dense (Subtype.val ⁻¹' U n : Set K) := by
      apply (denseRange_denseSeq K).mono
      intro x hx
      obtain ⟨j,hj⟩ := hx
      rw [← hj]
      exact hZU n (mem_range_self j)
    have hS : Dense S := dense_iInter_of_isOpen_nat
      (fun n => (hUo n).preimage continuous_subtype_val) hd
    have he : (Subtype.val : K → ℝ) '' S = G := by
      ext x
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨p.2, mem_iInter.mpr fun n => mem_iInter.mp hp n⟩
      · rintro ⟨hk,hu⟩
        exact ⟨⟨x,hk⟩,mem_iInter.mpr fun n => mem_iInter.mp hu n,rfl⟩
    intro x hx
    rw [← he]
    exact image_closure_subset_closure_image continuous_subtype_val
      ⟨⟨x,hx⟩,hS ⟨x,hx⟩,rfl⟩
  · apply le_zero_iff.mp
    exact ge_of_tendsto' hal fun n =>
      (measure_mono (inter_subset_right.trans (iInter_subset U n))).trans (hUV n).le

theorem meagre_null_not_generic :
    ∃ A : Set ℝ, MeasurableSet A ∧ IsMeagre A ∧ volume A = 0 ∧
      ¬ OMA.S_mo_290315.GenHaarNull A := by
  obtain ⟨K,hK,hKm,hKn,hKpos⟩ := fat_meagre_support
  obtain ⟨G,hG,hGK,hKG,hG0⟩ := null_dense_in_compact hK hKn
  exact ⟨G,hG.measurableSet,hKm.mono hGK,hG0,
    positiveClosure_not_genHaarNull hK hKn hKpos hKG hGK Subset.rfl hG⟩

end OMA.X_mo_290315

open Set MeasureTheory
open OMA.S_mo_290315 OMA.X_mo_290315

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290315.main) := by
  rintro ⟨⟨A,hA,hgen,hn⟩,_⟩
  obtain ⟨G,hG,hGn,hGA,hK,hpos⟩ := analytic_positiveClosure hA.analyticSet hn
  exact positiveClosure_not_genHaarNull hK (hGn.mono subset_closure) hpos Subset.rfl
    subset_closure hGA hG hgen
