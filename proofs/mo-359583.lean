import OMAStatements.S_mo_359583

namespace OMA_mo_359583

open Filter Set MeasureTheory
open scoped Topology

open OMA.S_mo_359583

private lemma range_lineX_eq : range lineX = {p : Space | p.2.1 = 0 ∧ p.2.2 = 0} := by
  ext ⟨x, y, z⟩
  simp only [mem_range, lineX, mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨t, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨x, rfl, rfl, rfl⟩

private lemma range_lineY_eq (z₀ : ℝ) : range (lineY z₀) = {p : Space | p.1 = 0 ∧ p.2.2 = z₀} := by
  ext ⟨x, y, z⟩
  simp only [mem_range, lineY, mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨t, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨y, rfl, rfl, rfl⟩

private lemma isClosed_range_lineX : IsClosed (range lineX) := by
  rw [range_lineX_eq]
  exact (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).inter
    (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const)

private lemma isClosed_range_lineY (z₀ : ℝ) : IsClosed (range (lineY z₀)) := by
  rw [range_lineY_eq]
  exact (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const)

private lemma isClosed_trace (z₀ : ℝ) : IsClosed (trace z₀) :=
  isClosed_range_lineX.union (isClosed_range_lineY z₀)

private lemma part1 (n : ℕ) :
    IsClosed (trace (height n)) ∧ Disjoint (range lineX) (range (lineY (height n))) := by
  refine ⟨isClosed_trace (height n), ?_⟩
  rw [Set.disjoint_left]
  rintro p ⟨t₁, rfl⟩ ⟨t₂, h⟩
  have hz : (0 : ℝ) = height n := by
    have := congr_arg (fun q : Space => q.2.2) h
    simpa [lineX, lineY] using this.symm
  have hpos : 0 < height n := by
    unfold height
    positivity
  linarith

private lemma dist_lineX_lineX (t t₀ : ℝ) : dist (lineX t) (lineX t₀) = |t - t₀| := by
  simp [lineX, Prod.dist_eq, Real.dist_eq]

private lemma dist_lineY_lineY (z t t₀ : ℝ) : dist (lineY z t) (lineY z t₀) = |t - t₀| := by
  simp [lineY, Prod.dist_eq, Real.dist_eq]

private lemma part2 (z : ℝ) (p : Space) : visible z p ↔ p ∈ trace z := by
  constructor
  · intro hvis
    by_contra hp
    have hopen : IsOpen (trace z)ᶜ := (isClosed_trace z).isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen p hp
    obtain ⟨R, a, b, _ha, _hb, hsupp, hne⟩ := hvis ε hε
    have ha0 : ∀ t : ℝ, a (lineX t) = 0 := by
      intro t
      have hdist : ε ≤ dist (lineX t) p := by
        by_contra hlt
        push Not at hlt
        exact hball (Metric.mem_ball.mpr hlt) (Or.inl ⟨t, rfl⟩)
      exact (hsupp _ hdist).1
    have hb0 : ∀ t : ℝ, b (lineY z t) = 0 := by
      intro t
      have hdist : ε ≤ dist (lineY z t) p := by
        by_contra hlt
        push Not at hlt
        exact hball (Metric.mem_ball.mpr hlt) (Or.inr ⟨t, rfl⟩)
      exact (hsupp _ hdist).2
    apply hne
    unfold current
    simp [ha0, hb0]
  · intro hp ε hε
    rcases hp with ⟨t₀, rfl⟩ | ⟨t₀, rfl⟩
    · let R : ℝ := |t₀| + ε + 1
      let a : Space → ℝ := fun q => max 0 (ε - dist q (lineX t₀))
      let b : Space → ℝ := fun _ => 0
      refine ⟨R, a, b, ?_, continuous_const, ?_, ?_⟩
      · exact continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
      · intro q hq
        refine ⟨?_, rfl⟩
        simp only [a, max_eq_left_iff]
        linarith
      · unfold current
        have hb0 : (∫ t in (-R)..R, b (lineY z t)) = 0 := by simp [b]
        rw [hb0, add_zero]
        have hle : -R ≤ R := by
          have : 0 ≤ |t₀| := abs_nonneg t₀
          linarith
        have hcont_f : Continuous (fun t : ℝ => a (lineX t)) :=
          (continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))).comp
            (continuous_id.prodMk (continuous_const.prodMk continuous_const))
        have hnonneg : ∀ t ∈ Set.Ioc (-R) R, 0 ≤ a (lineX t) := fun t _ => le_max_left _ _
        have ht₀_mem : t₀ ∈ Set.Icc (-R) R := by
          have h1 : -|t₀| ≤ t₀ := neg_abs_le t₀
          have h2 : t₀ ≤ |t₀| := le_abs_self t₀
          constructor <;> linarith
        have hpos_t₀ : 0 < a (lineX t₀) := by
          simp [a, hε]
        have hlt : -R < R := by
          have : 0 ≤ |t₀| := abs_nonneg t₀
          linarith
        have hint_pos : 0 < ∫ t in (-R)..R, a (lineX t) :=
          intervalIntegral.integral_pos hlt hcont_f.continuousOn hnonneg ⟨t₀, ht₀_mem, hpos_t₀⟩
        exact hint_pos.ne'
    · let R : ℝ := |t₀| + ε + 1
      let a : Space → ℝ := fun _ => 0
      let b : Space → ℝ := fun q => max 0 (ε - dist q (lineY z t₀))
      refine ⟨R, a, b, continuous_const, ?_, ?_, ?_⟩
      · exact continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
      · intro q hq
        refine ⟨rfl, ?_⟩
        simp only [b, max_eq_left_iff]
        linarith
      · unfold current
        have ha0 : (∫ t in (-R)..R, a (lineX t)) = 0 := by simp [a]
        rw [ha0, zero_add]
        have hcont_f : Continuous (fun t : ℝ => b (lineY z t)) :=
          (continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))).comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        have hnonneg : ∀ t ∈ Set.Ioc (-R) R, 0 ≤ b (lineY z t) := fun t _ => le_max_left _ _
        have ht₀_mem : t₀ ∈ Set.Icc (-R) R := by
          have h1 : -|t₀| ≤ t₀ := neg_abs_le t₀
          have h2 : t₀ ≤ |t₀| := le_abs_self t₀
          constructor <;> linarith
        have hpos_t₀ : 0 < b (lineY z t₀) := by
          simp [b, hε]
        have hlt : -R < R := by
          have : 0 ≤ |t₀| := abs_nonneg t₀
          linarith
        have hint_pos : 0 < ∫ t in (-R)..R, b (lineY z t) :=
          intervalIntegral.integral_pos hlt hcont_f.continuousOn hnonneg ⟨t₀, ht₀_mem, hpos_t₀⟩
        exact hint_pos.ne'

private lemma tendsto_height : Tendsto height atTop (𝓝 (0 : ℝ)) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have heq : height = fun n : ℕ => ((n : ℝ) + 1)⁻¹ := by
    ext n; simp [height, one_div]
  rwa [heq]

private lemma part3 (R : ℝ) (a b : Space → ℝ) (_ha : Continuous a) (hb : Continuous b) :
    Tendsto (fun n => current (height n) R a b) atTop (𝓝 (current 0 R a b)) := by
  unfold current
  refine tendsto_const_nhds.add ?_
  -- Bound `b (0, t, z)` on compact set `t ∈ uIcc (-R) R`, `z ∈ Icc 0 1`
  let K : Set (ℝ × ℝ) := Set.uIcc (-R) R ×ˢ Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_uIcc.prod isCompact_Icc
  have hcont_g : Continuous (fun p : ℝ × ℝ => ‖b (lineY p.2 p.1)‖) :=
    (hb.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))).norm
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hcont_g.continuousOn
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall (fun n => ?_)
    exact (hb.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · refine Eventually.of_forall (fun n => ?_)
    refine ae_of_all _ (fun t ht => ?_)
    have ht_mem : t ∈ Set.uIcc (-R) R := Set.uIoc_subset_uIcc ht
    have hz_mem : height n ∈ Set.Icc (0 : ℝ) 1 := by
      unfold height
      constructor
      · positivity
      · rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
    have hbd := hM (t, height n) ⟨ht_mem, hz_mem⟩
    simpa only [Real.norm_eq_abs, abs_abs] using hbd
  · exact intervalIntegrable_const
  · refine ae_of_all _ (fun t _ => ?_)
    have hline : Tendsto (fun n => lineY (height n) t) atTop (𝓝 (lineY 0 t)) := by
      unfold lineY
      exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_height)
    exact (hb.tendsto (lineY 0 t)).comp hline

private lemma part4 :
    ¬ ∃ tangent : trace 0 → ℝ, Continuous tangent ∧
      (∀ t : ℝ, t ≠ 0 → tangent (onX t) = 1) ∧
      (∀ t : ℝ, t ≠ 0 → tangent (onY t) = 0) := by
  rintro ⟨tangent, hcont, hX, hY⟩
  let origin : trace 0 := onX 0
  have hlimX : Tendsto (fun n : ℕ => onX (height n)) atTop (𝓝 origin) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n : ℕ => lineX (height n)) atTop (𝓝 (lineX 0))
    unfold lineX
    exact tendsto_height.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)
  have hlimY : Tendsto (fun n : ℕ => onY (height n)) atTop (𝓝 origin) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n : ℕ => lineY 0 (height n)) atTop (𝓝 (lineX 0))
    unfold lineX lineY
    exact tendsto_const_nhds.prodMk_nhds (tendsto_height.prodMk_nhds tendsto_const_nhds)
  have h1 : Tendsto (fun n : ℕ => tangent (onX (height n))) atTop (𝓝 (tangent origin)) :=
    (hcont.tendsto origin).comp hlimX
  have h0 : Tendsto (fun n : ℕ => tangent (onY (height n))) atTop (𝓝 (tangent origin)) :=
    (hcont.tendsto origin).comp hlimY
  have hheight_ne : ∀ n : ℕ, height n ≠ 0 := fun n => by
    unfold height; positivity
  have h1' : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (tangent origin)) :=
    h1.congr (fun n => hX (height n) (hheight_ne n))
  have h0' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (tangent origin)) :=
    h0.congr (fun n => hY (height n) (hheight_ne n))
  have heq1 : tangent origin = 1 := tendsto_nhds_unique h1' tendsto_const_nhds
  have heq0 : tangent origin = 0 := tendsto_nhds_unique h0' tendsto_const_nhds
  linarith

end OMA_mo_359583

theorem OMA.solution : type_of% @OMA.S_mo_359583.main :=
  ⟨OMA_mo_359583.part1, OMA_mo_359583.part2, OMA_mo_359583.part3, OMA_mo_359583.part4⟩
