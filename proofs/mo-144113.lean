import OMAStatements.S_mo_144113

namespace SimultaneousJumps

open OMA.S_mo_144113
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped Topology

lemma leftLim_tendsto_open {f : ℝ → ℝ} {s : Set ℝ} {x y : ℝ}
    (hs : IsOpen s) (hf : Tendsto f (𝓝[s] x) (𝓝 y)) :
    Tendsto f.leftLim (𝓝[s] x) (𝓝 y) := by
  apply (closed_nhds_basis y).tendsto_right_iff.2
  rintro K ⟨hK, hclosed⟩
  obtain ⟨A, hA, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hf hK)
  obtain ⟨B, hBA, hBo, hBx⟩ := mem_nhds_iff.mp hA
  have hevent : ∀ᶠ z in 𝓝[s] x, z ∈ B ∩ s :=
    inter_mem (nhdsWithin_le_nhds (hBo.mem_nhds hBx)) self_mem_nhdsWithin
  filter_upwards [hevent] with t ht
  apply hclosed.mem_of_mapClusterPt (mapClusterPt_leftLim f t)
  have hB : B ∩ s ∈ 𝓝[≤] t := nhdsWithin_le_nhds ((hBo.inter hs).mem_nhds ht)
  filter_upwards [hB] with z hz
  exact hsub ⟨hBA hz.1, hz.2⟩

lemma jump_small {f : ℝ → ℝ} (hf : Cadlag f) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] x, dist (f.leftLim t) (f t) < ε := by
  have hl := tendsto_leftLim_of_tendsto (hf.2 x)
  have hr : Tendsto f (𝓝[>] x) (𝓝 (f x)) :=
    (hf.1 x).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  constructor
  · have h := (leftLim_tendsto_open isOpen_Iio hl).dist hl
    rw [dist_self] at h
    exact h (Iio_mem_nhds hε)
  · have h := (leftLim_tendsto_open isOpen_Ioi hr).dist hr
    rw [dist_self] at h
    exact h (Iio_mem_nhds hε)

lemma countable_jumps {f : ℝ → ℝ} (hf : Cadlag f) :
    {t : ℝ | f.leftLim t ≠ f t}.Countable := by
  have hd (ε : ℚ) (hε : (0 : ℝ) < ε) :
      IsDiscrete {t : ℝ | (ε : ℝ) ≤ dist (f.leftLim t) (f t)} := by
    rw [isDiscrete_iff_nhdsNE]
    intro x _
    apply empty_mem_iff_bot.mp
    filter_upwards [(jump_small hf x hε).filter_mono inf_le_left,
      (eventually_mem_principal {t : ℝ | (ε : ℝ) ≤ dist (f.leftLim t) (f t)}).filter_mono inf_le_right]
      with y hys hyb
    exact (not_le_of_gt hys hyb).elim
  have hc : (⋃ ε : {q : ℚ // (0 : ℝ) < q},
      {t : ℝ | (ε.val : ℝ) ≤ dist (f.leftLim t) (f t)}).Countable :=
    countable_iUnion fun ε =>
      (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete (hd ε.val ε.prop)
  refine hc.mono ?_
  intro t ht
  obtain ⟨ε, hε, he⟩ := exists_rat_btwn (dist_pos.mpr ht)
  exact mem_iUnion.mpr ⟨⟨ε, hε⟩, he.le⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma fixed_time {Y : ℝ → Ω → ℝ} (hy : Levy P Y) (t : ℝ) :
    ∀ᵐ ω ∂P, (fun s => Y s ω).leftLim t = Y t ω := by
  obtain ⟨u, hu⟩ := Filter.exists_seq_tendsto (𝓝[<] t)
  have hc : Tendsto u atTop (𝓝 t) := hu.mono_right nhdsWithin_le_nhds
  have h₁ : TendstoInMeasure P (fun n => Y (u n)) atTop
      (fun ω => (fun s => Y s ω).leftLim t) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hy.measurable (u n)).aestronglyMeasurable)
    filter_upwards [hy.cadlag] with ω hω
    exact (tendsto_leftLim_of_tendsto (hω.2 t)).comp hu
  exact tendstoInMeasure_ae_unique h₁ ((hy.stochasticContinuous t).comp hc)

abbrev PairPaths := (ℝ → ℝ) × (ℝ → ℝ)

def witnessSet (N : ℕ) (ε : ℚ) (n : ℕ) (a b : ℚ) : Set PairPaths :=
  {p | (a : ℝ) ∈ Icc (-(N : ℝ)) N ∧ (b : ℝ) ∈ Icc (-(N : ℝ)) N ∧
    (a : ℝ) ≤ b ∧ (b : ℝ) - a < 1 / ((n : ℝ) + 1) ∧
    (ε : ℝ) ≤ dist (p.1 a) (p.1 b) ∧ (ε : ℝ) ≤ dist (p.2 a) (p.2 b)}

def bad (N : ℕ) (ε : ℚ) : Set PairPaths :=
  ⋂ n : ℕ, ⋃ a : ℚ, ⋃ b : ℚ, witnessSet N ε n a b

lemma bad_measurable (N : ℕ) (ε : ℚ) : MeasurableSet (bad N ε) := by
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro b
  unfold witnessSet
  have h₁ : Measurable fun p : PairPaths => dist (p.1 a) (p.1 b) :=
    ((measurable_pi_apply _).comp measurable_fst).dist
      ((measurable_pi_apply _).comp measurable_fst)
  have h₂ : Measurable fun p : PairPaths => dist (p.2 a) (p.2 b) :=
    ((measurable_pi_apply _).comp measurable_snd).dist
      ((measurable_pi_apply _).comp measurable_snd)
  exact (MeasurableSet.const _).inter <|
    (MeasurableSet.const _).inter <|
    (MeasurableSet.const _).inter <|
    (MeasurableSet.const _).inter <|
    (measurableSet_le measurable_const h₁).inter (measurableSet_le measurable_const h₂)

lemma eventually_straddle {f : ℝ → ℝ} {u v : ℕ → ℝ} {t ε : ℝ}
    (hf : Cadlag f) (hε : 0 < ε) (hu : Tendsto u atTop (𝓝 t))
    (hv : Tendsto v atTop (𝓝 t)) (hle : ∀ i, u i ≤ v i)
    (hbig : ∀ i, ε ≤ dist (f (u i)) (f (v i))) :
    ∀ᶠ i in atTop, u i < t ∧ t ≤ v i := by
  obtain ⟨δl, hδl, hl⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_leftLim_of_tendsto (hf.2 t)) (ε / 2) (by positivity)
  obtain ⟨δr, hδr, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hf.1 t).tendsto (ε / 2) (by positivity)
  have hδ : 0 < min δl δr := lt_min hδl hδr
  filter_upwards [hu (Metric.ball_mem_nhds t hδ), hv (Metric.ball_mem_nhds t hδ)]
    with i hi hj
  have hi₁ := (lt_min_iff.mp (Metric.mem_ball.mp hi)).1
  have hi₂ := (lt_min_iff.mp (Metric.mem_ball.mp hi)).2
  have hj₁ := (lt_min_iff.mp (Metric.mem_ball.mp hj)).1
  have hj₂ := (lt_min_iff.mp (Metric.mem_ball.mp hj)).2
  constructor
  · by_contra h
    have ha : t ≤ u i := le_of_not_gt h
    have hb := ha.trans (hle i)
    have htri := dist_triangle_right (f (u i)) (f (v i)) (f t)
    linarith [hr ha hi₂, hr hb hj₂, hbig i]
  · by_contra h
    have hb : v i < t := lt_of_not_ge h
    have ha := (hle i).trans_lt hb
    have htri := dist_triangle_right (f (u i)) (f (v i)) (f.leftLim t)
    linarith [hl ha hi₁, hl hb hj₁, hbig i]

lemma large_jump_of_sequences {f : ℝ → ℝ} {u v : ℕ → ℝ} {t ε : ℝ}
    (hf : Cadlag f) (hu : Tendsto u atTop (𝓝 t)) (hv : Tendsto v atTop (𝓝 t))
    (hside : ∀ᶠ i in atTop, u i < t ∧ t ≤ v i)
    (hbig : ∀ i, ε ≤ dist (f (u i)) (f (v i))) :
    ε ≤ dist (f.leftLim t) (f t) := by
  have hu' : Tendsto u atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, hside.mono fun _ h => h.1⟩
  have hv' : Tendsto v atTop (𝓝[≥] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv, hside.mono fun _ h => h.2⟩
  exact ge_of_tendsto' (((tendsto_leftLim_of_tendsto (hf.2 t)).comp hu').dist
    ((hf.1 t).tendsto.comp hv')) hbig

lemma bad_has_jumps {f g : ℝ → ℝ} (hf : Cadlag f) (hg : Cadlag g)
    {N : ℕ} {ε : ℚ} (hε : (0 : ℝ) < ε) (h : (f, g) ∈ bad N ε) :
    ∃ t, f.leftLim t ≠ f t ∧ g.leftLim t ≠ g t := by
  have h' (n : ℕ) : ∃ a b : ℚ, (f, g) ∈ witnessSet N ε n a b := by
    simpa only [mem_iUnion] using mem_iInter.mp h n
  choose a b hab using h'
  have ha (n : ℕ) : (a n : ℝ) ∈ Icc (-(N : ℝ)) N := (hab n).1
  obtain ⟨t, _, φ, hφ, hu⟩ := isCompact_Icc.tendsto_subseq ha
  let u : ℕ → ℝ := fun n => a (φ n)
  let v : ℕ → ℝ := fun n => b (φ n)
  have hu' : Tendsto u atTop (𝓝 t) := hu
  have hle (n : ℕ) : u n ≤ v n := (hab (φ n)).2.2.1
  have hdist (n : ℕ) : dist (v n) (u n) ≤ ((φ n : ℝ) + 1)⁻¹ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hle n))]
    simpa [one_div] using ((hab (φ n)).2.2.2.1).le
  have hwidth : Tendsto (fun n => ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
  have hv' : Tendsto v atTop (𝓝 t) :=
    hu'.congr_dist (squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [dist_comm]; exact hdist n) hwidth)
  have hF (n : ℕ) : (ε : ℝ) ≤ dist (f (u n)) (f (v n)) := (hab (φ n)).2.2.2.2.1
  have hG (n : ℕ) : (ε : ℝ) ≤ dist (g (u n)) (g (v n)) := (hab (φ n)).2.2.2.2.2
  have hside := eventually_straddle hf hε hu' hv' hle hF
  have hf' := large_jump_of_sequences hf hu' hv' hside hF
  have hg' := large_jump_of_sequences hg hu' hv' hside hG
  exact ⟨t, dist_pos.mp (hε.trans_le hf'), dist_pos.mp (hε.trans_le hg')⟩

lemma near_sides {f : ℝ → ℝ} (hf : Cadlag f) {t κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, (∀ a, a < t → dist a t < δ → dist (f a) (f.leftLim t) < κ) ∧
      (∀ b, t ≤ b → dist b t < δ → dist (f b) (f t) < κ) := by
  obtain ⟨δl, hδl, hl⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_leftLim_of_tendsto (hf.2 t)) κ hκ
  obtain ⟨δr, hδr, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hf.1 t).tendsto κ hκ
  exact ⟨min δl δr, lt_min hδl hδr,
    fun a ha h => hl ha (h.trans_le (min_le_left _ _)),
    fun b hb h => hr hb (h.trans_le (min_le_right _ _))⟩

lemma jumps_mem_bad {f g : ℝ → ℝ} (hf : Cadlag f) (hg : Cadlag g)
    {N : ℕ} {ε : ℚ} {t : ℝ} (ht : |t| < N)
    (hF : (ε : ℝ) < dist (f.leftLim t) (f t))
    (hG : (ε : ℝ) < dist (g.leftLim t) (g t)) :
    (f, g) ∈ bad N ε := by
  let κ := min (dist (f.leftLim t) (f t) - ε) (dist (g.leftLim t) (g t) - ε) / 3
  have hκ : 0 < κ := div_pos (lt_min (sub_pos.mpr hF) (sub_pos.mpr hG)) (by norm_num)
  obtain ⟨δf, hδf, hfl, hfr⟩ := near_sides hf (t := t) hκ
  obtain ⟨δg, hδg, hgl, hgr⟩ := near_sides hg (t := t) hκ
  apply mem_iInter.mpr
  intro n
  let δ := min (min δf δg) (1 / (((n : ℝ) + 1) * 3))
  have hδ : 0 < δ := lt_min (lt_min hδf hδg) (by positivity)
  have hδf' : δ ≤ δf := (min_le_left _ _).trans (min_le_left _ _)
  have hδg' : δ ≤ δg := (min_le_left _ _).trans (min_le_right _ _)
  have hδn : δ ≤ 1 / (((n : ℝ) + 1) * 3) := min_le_right _ _
  obtain ⟨a, ha₀, hat⟩ := exists_rat_btwn
    (max_lt (abs_lt.mp ht).1 (sub_lt_self t hδ))
  obtain ⟨b, htb, hb₀⟩ := exists_rat_btwn
    (lt_min (abs_lt.mp ht).2 (lt_add_of_pos_right t hδ))
  have ha₁ := (max_lt_iff.mp ha₀).1
  have hb₁ := (lt_min_iff.mp hb₀).1
  have haδ : dist (a : ℝ) t < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hat.le)]
    linarith [(max_lt_iff.mp ha₀).2]
  have hbδ : dist (b : ℝ) t < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htb.le)]
    linarith [(lt_min_iff.mp hb₀).2]
  apply mem_iUnion.mpr
  refine ⟨a, mem_iUnion.mpr ⟨b, ?_⟩⟩
  refine ⟨⟨ha₁.le, (hat.trans (abs_lt.mp ht).2).le⟩,
    ⟨((abs_lt.mp ht).1.trans htb).le, hb₁.le⟩, (hat.trans htb).le, ?_, ?_, ?_⟩
  · have he : (1 / (((n : ℝ) + 1) * 3)) * 3 = 1 / ((n : ℝ) + 1) := by
      field_simp
    linarith [(max_lt_iff.mp ha₀).2, (lt_min_iff.mp hb₀).2]
  · have hl := hfl _ hat (haδ.trans_le hδf')
    have hr := hfr _ htb.le (hbδ.trans_le hδf')
    have htri₁ := dist_triangle_left (f.leftLim t) (f t) (f (a : ℝ))
    have htri₂ := dist_triangle (f (a : ℝ)) (f (b : ℝ)) (f t)
    have hk : 3 * κ ≤ dist (f.leftLim t) (f t) - ε := by
      dsimp [κ]
      linarith [min_le_left (dist (f.leftLim t) (f t) - ε) (dist (g.leftLim t) (g t) - ε)]
    linarith
  · have hl := hgl _ hat (haδ.trans_le hδg')
    have hr := hgr _ htb.le (hbδ.trans_le hδg')
    have htri₁ := dist_triangle_left (g.leftLim t) (g t) (g (a : ℝ))
    have htri₂ := dist_triangle (g (a : ℝ)) (g (b : ℝ)) (g t)
    have hk : 3 * κ ≤ dist (g.leftLim t) (g t) - ε := by
      dsimp [κ]
      linarith [min_le_right (dist (f.leftLim t) (f t) - ε) (dist (g.leftLim t) (g t) - ε)]
    linarith

lemma bad_null {X Y : ℝ → Ω → ℝ} (hx : Levy P X) (hy : Levy P Y)
    (hind : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    (N : ℕ) (ε : ℚ) (hε : (0 : ℝ) < ε) :
    P {ω | ((fun t => X t ω), (fun t => Y t ω)) ∈ bad N ε} = 0 := by
  let F : Ω → ℝ → ℝ := fun ω t => X t ω
  let G : Ω → ℝ → ℝ := fun ω t => Y t ω
  have hFm : Measurable F := measurable_pi_iff.mpr hx.measurable
  have hGm : Measurable G := measurable_pi_iff.mpr hy.measurable
  change P ((fun ω => (F ω, G ω)) ⁻¹' bad N ε) = 0
  rw [← Measure.map_apply (hFm.prodMk hGm) (bad_measurable N ε),
    hind.map_prod_eq_prod_map_map hFm.aemeasurable hGm.aemeasurable,
    Measure.map_prod_map P P hFm hGm,
    Measure.map_apply (hFm.prodMap hGm) (bad_measurable N ε)]
  apply (Measure.measure_prod_null ((bad_measurable N ε).preimage
    (hFm.prodMap hGm))).mpr
  filter_upwards [hx.cadlag] with ω hω
  haveI : Countable {t : ℝ | (F ω).leftLim t ≠ F ω t} := countable_jumps hω
  have ha : ∀ᵐ ω' ∂P, ∀ t : {t : ℝ | (F ω).leftLim t ≠ F ω t},
      (G ω').leftLim t = G ω' t := ae_all_iff.mpr fun t => fixed_time hy t
  apply compl_mem_ae_iff.mp
  filter_upwards [ha, hy.cadlag] with ω' ha' hω'
  intro hm
  have hb : (F ω, G ω') ∈ bad N ε := hm
  obtain ⟨t, hft, hgt⟩ := bad_has_jumps hω hω' hε hb
  exact hgt (ha' ⟨t, hft⟩)

lemma result : type_of% @OMA.S_mo_144113.main := by
  intro Ω _ P _ X Y hx hy _ _ hind
  have hgood : ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ ε : {q : ℚ // (0 : ℝ) < q},
      ((fun t => X t ω), (fun t => Y t ω)) ∉ bad N ε.val := by
    refine ae_all_iff.mpr fun N => ae_all_iff.mpr fun ε => ?_
    exact compl_mem_ae_iff.mpr (bad_null hx hy hind N ε.val ε.prop)
  filter_upwards [hx.cadlag, hy.cadlag, hgood] with ω hxω hyω hω
  intro t
  by_contra! h
  have hp : 0 < min (dist ((fun s => X s ω).leftLim t) (X t ω))
      (dist ((fun s => Y s ω).leftLim t) (Y t ω)) :=
    lt_min (dist_pos.mpr h.1) (dist_pos.mpr h.2)
  obtain ⟨ε, hε, he⟩ := exists_rat_btwn hp
  obtain ⟨N, hN⟩ := exists_nat_gt |t|
  exact hω N ⟨ε, hε⟩ (jumps_mem_bad hxω hyω hN (lt_min_iff.mp he).1 (lt_min_iff.mp he).2)

end SimultaneousJumps

theorem OMA.solution : type_of% @OMA.S_mo_144113.main :=
  SimultaneousJumps.result
