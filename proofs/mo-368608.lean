import OMAStatements.S_mo_368608

namespace NullSpheresAux

open MeasureTheory Set Filter Function Topology Metric OMA.S_mo_368608
open scoped ENNReal

lemma near_null {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
    {S : Set Z} (hS : MeasurableSet S) {D : Z → ℝ} (hD : Measurable D)
    (hn : ν {z | z ∈ S ∧ D z = 0} = 0) {a : ℝ≥0∞} (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ν {z | z ∈ S ∧ |D z| ≤ ε} < a := by
  obtain ⟨r, hr, hrp, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  let A (n : ℕ) := {z | z ∈ S ∧ |D z| ≤ r n}
  have hAm (n) : MeasurableSet (A n) := hS.inter (measurableSet_le hD.abs measurable_const)
  have hAa : Antitone A := fun i j hij _ hz => ⟨hz.1, hz.2.trans (hr.antitone hij)⟩
  have hI : (⋂ n, A n) = {z | z ∈ S ∧ D z = 0} := by
    ext z
    simp only [mem_iInter]
    constructor
    · intro hz
      refine ⟨(hz 0).1, ?_⟩
      by_contra hz0
      obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (abs_pos.mpr hz0))).exists
      exact (not_lt_of_ge (hz n).2) hn
    · intro hz n
      refine ⟨hz.1, ?_⟩
      rw [hz.2, abs_zero]
      exact (hrp n).1.le
  have he : (⨅ n, ν (A n)) = 0 := by
    rw [← hAa.measure_iInter (fun n => (hAm n).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩, hI, hn]
  obtain ⟨n, hn'⟩ := iInf_lt_iff.mp (he.symm ▸ ha)
  exact ⟨r n, (hrp n).1, hn'⟩

lemma affine_null {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsFiniteMeasure ν]
    {A B : Z → ℝ} (hA : Measurable A) (hB : Measurable B) :
    ∀ᵐ t : ℝ ∂volume, ν {z | B z ≠ 0 ∧ A z + t * B z = 0} = 0 := by
  let P := fun (t : ℝ) (z : Z) => ¬ (B z ≠ 0 ∧ A z + t * B z = 0)
  have hmeas : MeasurableSet {w : ℝ × Z | P w.1 w.2} := by
    exact (((measurableSet_eq_fun (hB.comp measurable_snd) measurable_const).compl).inter
      (measurableSet_eq_fun ((hA.comp measurable_snd).add
        (measurable_fst.mul (hB.comp measurable_snd))) measurable_const)).compl
  have h : ∀ᵐ t : ℝ ∂volume, ∀ᵐ z ∂ν, P t z :=
    (Measure.ae_ae_comm (μ := volume) (ν := ν) hmeas).mpr (ae_of_all _ fun z => by
      rw [ae_iff]
      apply Set.Subsingleton.measure_zero
      intro t ht u hu
      change ¬ P t z at ht
      change ¬ P u z at hu
      obtain ⟨htB, htE⟩ := not_not.mp ht
      obtain ⟨_, huE⟩ := not_not.mp hu
      exact mul_right_cancel₀ htB (by linarith))
  filter_upwards [h] with t ht
  simpa [ae_iff, P] using ht

variable {X : Type*} [MetricSpace X]

def cone (p : X) : Set C(X, ℝ) := {f | f p = 0 ∧ ∀ x, 0 ≤ f x}

lemma cone_closed (p : X) : IsClosed (cone p) := by
  have h₁ : IsClosed {f : C(X, ℝ) | f p = 0} :=
    isClosed_eq (continuous_eval_const p) continuous_const
  have h₂ : IsClosed (⋂ x, {f : C(X, ℝ) | 0 ≤ f x}) :=
    isClosed_iInter fun x => isClosed_le continuous_const (continuous_eval_const x)
  convert h₁.inter h₂ using 1
  ext f
  simp [cone]

def gap (p : X) (f : C(X, ℝ)) (z : X × X) : ℝ :=
  dist p z.1 + f z.1 - (dist p z.2 + f z.2)

def slope (φ : C(X, ℝ)) (z : X × X) : ℝ := φ z.1 - φ z.2

lemma gap_continuous (p : X) (f : C(X, ℝ)) : Continuous (gap p f) :=
  ((continuous_const.dist continuous_fst).add (f.continuous.comp continuous_fst)).sub
    ((continuous_const.dist continuous_snd).add (f.continuous.comp continuous_snd))

lemma slope_continuous (φ : C(X, ℝ)) : Continuous (slope φ) :=
  (φ.continuous.comp continuous_fst).sub (φ.continuous.comp continuous_snd)

lemma gap_bound [CompactSpace X] (p : X) (f g : C(X, ℝ)) (z : X × X) :
    |gap p f z| ≤ |gap p g z| + 2 * dist f g := by
  have h (x : X) : |f x - g x| ≤ dist f g := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using (f - g).norm_coe_le_norm x
  obtain ⟨h₁, h₂⟩ := abs_le.mp (h z.1)
  obtain ⟨h₃, h₄⟩ := abs_le.mp (h z.2)
  have hG := abs_le.mp (le_refl |gap p g z|)
  unfold gap at *
  exact abs_le.mpr ⟨by linarith [hG.1], by linarith [hG.2]⟩

section GoodSets

variable [MeasurableSpace X]

def good (ν : Measure (X × X)) (p : X) (φ : C(X, ℝ)) (a : ℝ≥0∞) : Set (cone p) :=
  {f | ∃ ε : ℝ, 0 < ε ∧ ν {z | slope φ z ≠ 0 ∧ |gap p f.1 z| ≤ ε} < a}

lemma good_open [CompactSpace X] (ν : Measure (X × X)) (p : X) (φ : C(X, ℝ)) (a : ℝ≥0∞) :
    IsOpen (good ν p φ a) := by
  rw [Metric.isOpen_iff]
  rintro f ⟨ε, hε, hν⟩
  refine ⟨ε / 4, by positivity, ?_⟩
  intro g hg
  change dist g f < ε / 4 at hg
  refine ⟨ε / 2, by positivity, (measure_mono ?_).trans_lt hν⟩
  intro z hz
  refine ⟨hz.1, ?_⟩
  have hg' : dist f.1 g.1 < ε / 4 := by
    change dist f g < ε / 4
    rwa [dist_comm]
  have hB := gap_bound p f.1 g.1 z
  exact le_of_lt (by linarith [hz.2])

lemma good_dense [CompactSpace X] [BorelSpace X] (ν : Measure (X × X)) [IsFiniteMeasure ν] (p : X)
    (φ : C(X, ℝ)) (hφ : φ ∈ cone p) {a : ℝ≥0∞} (ha : 0 < a) :
    Dense (good ν p φ a) := by
  rw [Metric.dense_iff]
  intro f ε hε
  let b := ε / (‖φ‖ + 1)
  have hb : 0 < b := by dsimp [b]; positivity
  have hI : volume (Ioo 0 b) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hb).ne'
  have hAE := affine_null ν (gap_continuous p f.1).measurable (slope_continuous φ).measurable
  obtain ⟨t, htI, ht⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hI (hAE.filter_mono ae_restrict_le)
  let g : cone p := ⟨f.1 + t • φ, by
    constructor
    · change f.1 p + t * φ p = 0
      rw [f.2.1, hφ.1, mul_zero, add_zero]
    · intro x
      change 0 ≤ f.1 x + t * φ x
      exact add_nonneg (f.2.2 x) (mul_nonneg htI.1.le (hφ.2 x))⟩
  refine ⟨g, ?_, ?_⟩
  · change dist (f.1 + t • φ) f.1 < ε
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos htI.1]
    have hh := (lt_div_iff₀ (by positivity : 0 < ‖φ‖ + 1)).mp htI.2
    nlinarith [htI.1.le]
  · have hgap (z : X × X) : gap p g.1 z = gap p f.1 z + t * slope φ z := by
      change dist p z.1 + (f.1 z.1 + t * φ z.1) -
        (dist p z.2 + (f.1 z.2 + t * φ z.2)) = _
      dsimp [gap, slope]
      ring
    have H : ν {z | slope φ z ≠ 0 ∧ gap p g.1 z = 0} = 0 := by
      simpa only [hgap] using ht
    exact near_null ((measurableSet_eq_fun (slope_continuous φ).measurable measurable_const).compl)
      (gap_continuous p g.1).measurable H ha

end GoodSets

lemma separating_cone [CompactSpace X] [Nonempty X] (p : X) :
    ∃ φ : ℕ → C(X, ℝ), (∀ n, φ n ∈ cone p) ∧
      ∀ x y : X, x ≠ y → ∃ n, φ n x ≠ φ n y := by
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq X
  let k : C(X, ℝ) := ⟨dist p, continuous_const.dist continuous_id⟩
  let φ : ℕ → C(X, ℝ)
    | 0 => k
    | n + 1 => k * ⟨fun x => dist x (a n), continuous_id.dist continuous_const⟩
  refine ⟨φ, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact ⟨dist_self p, fun _ => dist_nonneg⟩
    | succ n =>
      refine ⟨?_, fun _ => mul_nonneg dist_nonneg dist_nonneg⟩
      change dist p p * dist p (a n) = 0
      rw [dist_self, zero_mul]
  · intro x y h
    by_contra! hφ
    have hd : dist p x = dist p y := hφ 0
    have hp : dist p x ≠ 0 := fun hz =>
      h ((dist_eq_zero.mp hz).symm.trans (dist_eq_zero.mp (hd.symm.trans hz)))
    have hD : (fun c : X => dist x c) = (fun c : X => dist y c) := by
      apply Continuous.ext_on ha (continuous_const.dist continuous_id)
        (continuous_const.dist continuous_id)
      rintro c ⟨n, rfl⟩
      have hn := hφ (n + 1)
      change dist p x * dist x (a n) = dist p y * dist y (a n) at hn
      rw [← hd] at hn
      exact mul_left_cancel₀ hp hn
    exact h (dist_eq_zero.mp ((congrFun hD y).trans (dist_self y)))

section NullLevels

variable [MeasurableSpace X] [BorelSpace X]

lemma diagonal_null [CompactSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (μ.prod μ) {z : X × X | z.1 = z.2} = 0 := by
  have hD : MeasurableSet {z : X × X | z.1 = z.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  apply (Measure.measure_prod_null hD).2
  refine ae_of_all _ fun x => ?_
  have hh : Prod.mk x ⁻¹' {z : X × X | z.1 = z.2} = {x} := by
    ext y
    simp [eq_comm]
  simp [hh]

lemma null_levels [CompactSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (p : X) :
    ∃ f : C(X, ℝ), f p = 0 ∧ (∀ x, 0 ≤ f x) ∧
      ∀ r : ℝ, μ {x | dist p x + f x = r} = 0 := by
  have : Nonempty X := ⟨p⟩
  let _ : CompleteSpace (cone p) := (cone_closed p).completeSpace_coe
  let _ : Nonempty (cone p) := ⟨⟨0, by simp [cone]⟩⟩
  obtain ⟨φ, hφ, hsep⟩ := separating_cone p
  obtain ⟨a, _, hap, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ≥0∞) < 1)
  let ν := μ.prod μ
  let U (i : ℕ × ℕ) := good ν p (φ i.1) (a i.2)
  have hU : Dense (⋂ i, U i) := dense_iInter_of_isOpen
    (fun i => good_open ν p (φ i.1) (a i.2))
    (fun i => good_dense ν p (φ i.1) (hφ i.1) (hap i.2).1)
  obtain ⟨f, hf⟩ := hU.nonempty
  let Cn (n : ℕ) := {z : X × X | slope (φ n) z ≠ 0 ∧ gap p f.1 z = 0}
  have hzero (n : ℕ) : ν (Cn n) = 0 := by
    apply le_antisymm _ bot_le
    by_contra! hp
    obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hp)).exists
    have hgood : f ∈ U (n, m) := mem_iInter.mp hf (n, m)
    obtain ⟨ε, he, hm'⟩ := hgood
    have hh : Cn n ⊆ {z | slope (φ n) z ≠ 0 ∧ |gap p f.1 z| ≤ ε} := by
      intro z hz
      exact ⟨hz.1, by simp [hz.2, he.le]⟩
    exact (not_lt_of_ge (measure_mono hh)) (hm'.trans hm)
  refine ⟨f.1, f.2.1, f.2.2, ?_⟩
  intro r
  let L := {x : X | dist p x + f.1 x = r}
  have hsub : L ×ˢ L ⊆ {z : X × X | z.1 = z.2} ∪ ⋃ n, Cn n := by
    intro z hz
    by_cases he : z.1 = z.2
    · exact Or.inl he
    · obtain ⟨n, hn⟩ := hsep z.1 z.2 he
      have hz1 : dist p z.1 + f.1 z.1 = r := hz.1
      have hz2 : dist p z.2 + f.1 z.2 = r := hz.2
      exact Or.inr (mem_iUnion.mpr ⟨n, sub_ne_zero.mpr hn, by simp [gap, hz1, hz2]⟩)
  have hL : ν (L ×ˢ L) = 0 := measure_mono_null hsub
    (measure_union_null (diagonal_null μ) (measure_iUnion_null hzero))
  rw [show ν = μ.prod μ from rfl, Measure.prod_prod] at hL
  exact (mul_eq_zero.mp hL).elim id id

end NullLevels

lemma enhanced_dist_topology (f : C(X, ℝ)) (s : Set X) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, dist x y + |f x - f y| < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hs x hx
    refine ⟨ε, hε, fun y hy => hsub ?_⟩
    rw [mem_ball, dist_comm]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hy
  · intro hs
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨ε, hε, hsub⟩ := hs x hx
    have hc : Continuous fun y => dist x y + |f x - f y| :=
      (continuous_const.dist continuous_id).add ((continuous_const.sub f.continuous).abs)
    have hopen : IsOpen {y | dist x y + |f x - f y| < ε} :=
      isOpen_lt hc continuous_const
    have hx' : x ∈ {y | dist x y + |f x - f y| < ε} := by simpa using hε
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hopen x hx'
    exact ⟨δ, hδ, fun y hy => hsub y (hδsub hy)⟩

noncomputable abbrev enhanced_metric (f : C(X, ℝ)) : MetricSpace X :=
  MetricSpace.ofDistTopology (fun x y => dist x y + |f x - f y|)
    (by intro x; simp)
    (by intro x y; rw [dist_comm x y, abs_sub_comm (f x) (f y)])
    (by intro x y z; linarith [dist_triangle x y z, abs_sub_le (f x) (f y) (f z)])
    (enhanced_dist_topology f)
    (by intro x y h; exact dist_eq_zero.mp (by
          linarith [dist_nonneg (x := x) (y := y), abs_nonneg (f x - f y)]))

variable [MeasurableSpace X] [BorelSpace X]

lemma null_metric [CompactSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ] (p : X) :
    ∃ d : MetricSpace X, NullBallFrontiers μ d p := by
  obtain ⟨f, hf0, hfn, hfl⟩ := null_levels μ p
  refine ⟨enhanced_metric f, rfl, fun r _ => ?_⟩
  have hball : @Metric.ball X (enhanced_metric f).toPseudoMetricSpace p r =
      {x | dist p x + f x < r} := by
    ext x
    change dist x p + |f x - f p| < r ↔ dist p x + f x < r
    rw [dist_comm x p, hf0, sub_zero, abs_of_nonneg (hfn x)]
  rw [hball]
  exact measure_mono_null
    (frontier_lt_subset_eq ((continuous_const.dist continuous_id).add f.continuous) continuous_const)
    (hfl r)

lemma no_atoms_minimal [Infinite X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (hmin : ∀ x, DenseRange fun n : ℕ => T^[n] x)
    (hT : MeasurePreserving T μ μ) : NullSingletonClass μ := by
  constructor
  intro x
  by_contra hx
  let O := Set.range fun n : ℕ => T^[n] x
  have hInf : O.Infinite := by
    intro hfin
    have hO : O = univ := hfin.isClosed.closure_eq.symm.trans (hmin x).closure_eq
    exact infinite_univ (hO ▸ hfin)
  have htop : μ O = ∞ := hInf.meas_eq_top ⟨μ {x}, hx, ?_⟩
  · exact (measure_ne_top μ O) htop
  · rintro y ⟨n, rfl⟩
    change μ {x} ≤ μ {T^[n] x}
    rw [← (hT.iterate n).measure_preimage (MeasurableSet.singleton (T^[n] x)).nullMeasurableSet]
    apply measure_mono
    simp

lemma solve [CompactSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [Nonempty X]
    (T : X → X) (hmin : ∀ x, DenseRange fun n : ℕ => T^[n] x)
    (hT : MeasurePreserving T μ μ) :
    ∃ (p : X) (d : MetricSpace X), NullBallFrontiers μ d p := by
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  cases finite_or_infinite X with
  | inl _ =>
    refine ⟨p, inferInstance, rfl, fun r _ => ?_⟩
    rw [(isClopen_discrete (Metric.ball p r)).frontier_eq, measure_empty]
  | inr _ =>
    let _ := no_atoms_minimal μ T hmin hT
    obtain ⟨d, hd⟩ := null_metric μ p
    exact ⟨p, d, hd⟩

end NullSpheresAux

theorem OMA.solution : type_of% @OMA.S_mo_368608.main := by
  intro X _ _ _ _ _ T _ hmin μ _ hT _
  exact NullSpheresAux.solve μ T hmin hT
