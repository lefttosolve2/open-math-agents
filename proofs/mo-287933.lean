import OMAStatements.S_mo_287933

open OMA.S_mo_287933 MeasureTheory ProbabilityTheory

private noncomputable def e2 : Space3 := EuclideanSpace.single 2 1

private lemma norm_e2 : ‖e2‖ = 1 := by simp [e2]

private lemma e2_ne_zero : e2 ≠ 0 := by
  intro h; have := norm_e2; simp [h] at this

private noncomputable def goodSet : Set (Space3 × UnitSphere) :=
  (Metric.ball (0 : Space3) (1 / 3)) ×ˢ {u : UnitSphere | ‖(u : Space3) - e2‖ < 1 / 4}

private lemma isOpen_goodSet : IsOpen goodSet :=
  Metric.isOpen_ball.prod (isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const)

private lemma pierces_of_mem_goodSet {d : Space3 × UnitSphere} (hd : d ∈ goodSet) :
    Pierces d 0 e2 := by
  rcases hd with ⟨hc, hu⟩
  rw [Metric.mem_ball, dist_zero_right] at hc
  simp only [Set.mem_ofPred_eq] at hu
  have hu_norm : ‖(d.2 : Space3)‖ = 1 := mem_sphere_zero_iff_norm.mp d.2.2
  have h_inner_ge : 3 / 4 < inner ℝ (d.2 : Space3) e2 := by
    have hcs : |inner ℝ ((d.2 : Space3) - e2) e2| ≤ ‖(d.2 : Space3) - e2‖ * ‖e2‖ :=
      abs_real_inner_le_norm _ _
    rw [norm_e2, mul_one] at hcs
    have h1 : inner ℝ (d.2 : Space3) e2 = inner ℝ e2 e2 + inner ℝ ((d.2 : Space3) - e2) e2 := by
      rw [inner_sub_left]; ring
    have h2 : inner ℝ e2 e2 = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, norm_e2, one_pow]
    linarith [(abs_le.mp hcs).1]
  refine ⟨inner ℝ d.1 (d.2 : Space3) / inner ℝ (d.2 : Space3) e2, ?_, ?_⟩
  · simp only [zero_add, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
    rw [real_inner_comm e2 (d.2 : Space3),
      div_mul_cancel₀ _ (by rw [real_inner_comm]; linarith : inner ℝ e2 (d.2 : Space3) ≠ 0),
      sub_self]
  · simp only [zero_add]
    have h_cs2 : |inner ℝ d.1 (d.2 : Space3)| ≤ ‖d.1‖ * ‖(d.2 : Space3)‖ :=
      abs_real_inner_le_norm _ _
    rw [hu_norm, mul_one] at h_cs2
    calc ‖(inner ℝ d.1 (d.2 : Space3) / inner ℝ (d.2 : Space3) e2) • e2 - d.1‖
        ≤ ‖(inner ℝ d.1 (d.2 : Space3) / inner ℝ (d.2 : Space3) e2) • e2‖ + ‖d.1‖ := norm_sub_le _ _
      _ = |inner ℝ d.1 (d.2 : Space3)| / |inner ℝ (d.2 : Space3) e2| + ‖d.1‖ := by
          rw [norm_smul, Real.norm_eq_abs, norm_e2, mul_one, abs_div]
      _ ≤ ‖d.1‖ / (3 / 4) + ‖d.1‖ := by
          rw [abs_of_pos (by linarith : 0 < inner ℝ (d.2 : Space3) e2)]; gcongr
      _ ≤ 1 := by linarith

private lemma isProb_diskMeasure {R : ℝ} (hR : 1 < R) :
    IsProbabilityMeasure (diskMeasure R) := by
  have hb0 : volume (Metric.ball (0 : Space3) R) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero _ ⟨0, Metric.mem_ball_self (by linarith)⟩
  have : IsProbabilityMeasure (volume[|Metric.ball (0 : Space3) R]) :=
    cond_isProbabilityMeasure_of_finite hb0 measure_ball_lt_top.ne
  have hs0 : volume.toSphere (Set.univ : Set UnitSphere) ≠ 0 := fun h =>
    Measure.toSphere_ne_zero (volume : Measure Space3) (Measure.measure_univ_eq_zero.mp h)
  have : IsProbabilityMeasure (volume.toSphere[|Set.univ]) :=
    cond_isProbabilityMeasure hs0
  unfold diskMeasure
  infer_instance

private lemma diskMeasure_goodSet_pos {R : ℝ} (hR : 1 < R) :
    0 < (diskMeasure R).real goodSet := by
  have _ := isProb_diskMeasure hR
  have h1 : (volume[|Metric.ball (0 : Space3) R]) (Metric.ball (0 : Space3) (1 / 3)) ≠ 0 := by
    rw [cond_apply measurableSet_ball]
    have hsub : Metric.ball (0 : Space3) R ∩ Metric.ball (0 : Space3) (1 / 3) =
        Metric.ball (0 : Space3) (1 / 3) := by
      ext x; simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
      exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩
    rw [hsub]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne)
      (Metric.isOpen_ball.measure_ne_zero _ ⟨0, Metric.mem_ball_self (by norm_num)⟩)
  have h2 : (volume.toSphere[|Set.univ]) {u : UnitSphere | ‖(u : Space3) - e2‖ < 1 / 4} ≠ 0 := by
    rw [cond_apply MeasurableSet.univ, Set.univ_inter]
    have ho : IsOpen {u : UnitSphere | ‖(u : Space3) - e2‖ < 1 / 4} :=
      isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const
    have hne : Set.Nonempty {u : UnitSphere | ‖(u : Space3) - e2‖ < 1 / 4} :=
      ⟨⟨e2, by simp [norm_e2]⟩, by simp⟩
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_lt_top _ _).ne) (ho.measure_ne_zero _ hne)
  have hp : diskMeasure R goodSet ≠ 0 := by
    unfold diskMeasure goodSet; rw [Measure.prod_prod]; exact mul_ne_zero h1 h2
  exact ENNReal.toReal_pos hp (measure_ne_top _ _)

private lemma linePiercings_le {n : ℕ} (ω : Fin n → Space3 × UnitSphere) (p v : Space3) :
    linePiercings ω p v ≤ n := by
  classical
  simpa [linePiercings] using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _)

private lemma maxPiercings_le {n : ℕ} (ω : Fin n → Space3 × UnitSphere) :
    maxPiercings ω ≤ n :=
  csSup_le ⟨linePiercings ω 0 e2, 0, e2, e2_ne_zero, rfl⟩ fun _ ⟨p, v, _, hk⟩ =>
    hk ▸ linePiercings_le ω p v

private lemma linePiercings_le_maxPiercings {n : ℕ} (ω : Fin n → Space3 × UnitSphere)
    {p v : Space3} (hv : v ≠ 0) : linePiercings ω p v ≤ maxPiercings ω :=
  le_csSup ⟨n, fun _ ⟨p', v', _, hk⟩ => hk ▸ linePiercings_le ω p' v'⟩ ⟨p, v, hv, rfl⟩

private lemma measurableSet_le_maxPiercings (n k : ℕ) :
    MeasurableSet {ω : Fin n → Space3 × UnitSphere | k ≤ maxPiercings ω} := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have heq : {ω : Fin n → Space3 × UnitSphere | k ≤ maxPiercings ω} =
      ⋃ M : ℕ, {ω | (∀ i, ‖(ω i).1‖ ≤ (M : ℝ)) ∧ k ≤ maxPiercings ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.2⟩
    obtain ⟨M, hM⟩ := exists_nat_ge (∑ i : Fin n, ‖(ω i).1‖)
    exact ⟨M, fun i => (Finset.single_le_sum (f := fun j => ‖(ω j).1‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)).trans hM, h⟩
  rw [heq]; refine MeasurableSet.iUnion fun M => ?_
  let K1 : Set Space3 := Metric.closedBall 0 ((M : ℝ) + 1)
  let K2 : Set Space3 := Metric.sphere 0 1
  let K3 : Set ℝ := Set.Icc (-(2 * (M : ℝ) + 2)) (2 * (M : ℝ) + 2)
  have : CompactSpace K1 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace K2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace K3 := isCompact_iff_compactSpace.mp isCompact_Icc
  let P : ((Fin n → Space3 × UnitSphere) × (↥K1 × ↥K2)) × ↥K3 → Fin n → Prop :=
    fun x i =>
      inner ℝ (x.1.2.1.1 + x.2.1 • x.1.2.2.1 - (x.1.1 i).1) ((x.1.1 i).2 : Space3) = 0 ∧
        ‖x.1.2.1.1 + x.2.1 • x.1.2.2.1 - (x.1.1 i).1‖ ≤ 1
  have hP_closed : ∀ i : Fin n,
      IsClosed {x : ((Fin n → Space3 × UnitSphere) × (↥K1 × ↥K2)) × ↥K3 | P x i} := fun i => by
    have hc1 : Continuous fun x : ((Fin n → Space3 × UnitSphere) × (↥K1 × ↥K2)) × ↥K3 =>
        x.1.2.1.1 + x.2.1 • x.1.2.2.1 - (x.1.1 i).1 := by fun_prop
    have hc2 : Continuous fun x : ((Fin n → Space3 × UnitSphere) × (↥K1 × ↥K2)) × ↥K3 =>
        ((x.1.1 i).2 : Space3) := by fun_prop
    have h1 : IsClosed {x : ((Fin n → Space3 × UnitSphere) × (↥K1 × ↥K2)) × ↥K3 |
        inner ℝ (x.1.2.1.1 + x.2.1 • x.1.2.2.1 - (x.1.1 i).1) ((x.1.1 i).2 : Space3) = 0} :=
      isClosed_eq (hc1.inner hc2) continuous_const
    have h2 : IsClosed {x : ((Fin n → Space3 × UnitSphere) × (↥K1 × ↥K2)) × ↥K3 |
        ‖x.1.2.1.1 + x.2.1 • x.1.2.2.1 - (x.1.1 i).1‖ ≤ 1} :=
      isClosed_le hc1.norm continuous_const
    exact h1.inter h2
  have hProj1 : ∀ i : Fin n, IsClosed
      {y : (Fin n → Space3 × UnitSphere) × (↥K1 × ↥K2) | ∃ t : ↥K3, P (y, t) i} := fun i => by
    have : {y : (Fin n → Space3 × UnitSphere) × (↥K1 × ↥K2) | ∃ t : ↥K3, P (y, t) i} =
        Prod.fst '' {x : ((Fin n → Space3 × UnitSphere) × (↥K1 × ↥K2)) × ↥K3 | P x i} := by
      ext y
      exact ⟨fun ⟨t, ht⟩ => ⟨(y, t), ht, rfl⟩, fun ⟨x, hx, hxy⟩ => ⟨x.2, by subst hxy; exact hx⟩⟩
    rw [this]; exact isClosedMap_fst_of_compactSpace _ (hP_closed i)
  have hFin : IsClosed
      {y : (Fin n → Space3 × UnitSphere) × (↥K1 × ↥K2) |
        ∃ S : Finset (Fin n), k ≤ S.card ∧ ∀ i ∈ S, ∃ t : ↥K3, P (y, t) i} := by
    have : {y : (Fin n → Space3 × UnitSphere) × (↥K1 × ↥K2) |
          ∃ S : Finset (Fin n), k ≤ S.card ∧ ∀ i ∈ S, ∃ t : ↥K3, P (y, t) i} =
        ⋃ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => k ≤ S.card),
          ⋂ i ∈ S, {y | ∃ t : ↥K3, P (y, t) i} := by
      ext y; simp
    rw [this]
    exact isClosed_biUnion_finset fun S _ =>
      isClosed_iInter fun i => isClosed_iInter fun _ => hProj1 i
  have hProj2 : IsClosed
      {ω : Fin n → Space3 × UnitSphere | ∃ pv : ↥K1 × ↥K2,
        ∃ S : Finset (Fin n), k ≤ S.card ∧ ∀ i ∈ S, ∃ t : ↥K3, P ((ω, pv), t) i} := by
    have : {ω : Fin n → Space3 × UnitSphere | ∃ pv : ↥K1 × ↥K2,
          ∃ S : Finset (Fin n), k ≤ S.card ∧ ∀ i ∈ S, ∃ t : ↥K3, P ((ω, pv), t) i} =
        Prod.fst '' {y : (Fin n → Space3 × UnitSphere) × (↥K1 × ↥K2) |
          ∃ S : Finset (Fin n), k ≤ S.card ∧ ∀ i ∈ S, ∃ t : ↥K3, P (y, t) i} := by
      ext ω
      exact ⟨fun ⟨pv, h⟩ => ⟨(ω, pv), h, rfl⟩, fun ⟨y, hy, hyω⟩ => ⟨y.2, by subst hyω; exact hy⟩⟩
    rw [this]; exact isClosedMap_fst_of_compactSpace _ hFin
  have hBM : IsClosed {ω : Fin n → Space3 × UnitSphere | ∀ i, ‖(ω i).1‖ ≤ (M : ℝ)} := by
    have heqBM : {ω : Fin n → Space3 × UnitSphere | ∀ i, ‖(ω i).1‖ ≤ (M : ℝ)} =
        ⋂ i : Fin n, {ω : Fin n → Space3 × UnitSphere | ‖(ω i).1‖ ≤ (M : ℝ)} := by ext; simp
    rw [heqBM]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have hSet_eq : {ω : Fin n → Space3 × UnitSphere | (∀ i, ‖(ω i).1‖ ≤ (M : ℝ)) ∧ k ≤ maxPiercings ω} =
      {ω | ∀ i, ‖(ω i).1‖ ≤ (M : ℝ)} ∩
        {ω | ∃ pv : ↥K1 × ↥K2, ∃ S : Finset (Fin n), k ≤ S.card ∧ ∀ i ∈ S, ∃ t : ↥K3, P ((ω, pv), t) i} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hBM', hk⟩ => ⟨hBM', ?_⟩, fun ⟨hBM', pv, S, hSk, hS⟩ => ⟨hBM', ?_⟩⟩
    · have hmem : maxPiercings ω ∈ {m : ℕ | ∃ p v : Space3, v ≠ 0 ∧ linePiercings ω p v = m} :=
        Nat.sSup_mem ⟨linePiercings ω 0 e2, 0, e2, e2_ne_zero, rfl⟩
          ⟨n, fun m ⟨p, v, _, hm⟩ => hm ▸ linePiercings_le ω p v⟩
      obtain ⟨p0, v0, hv0, hpv0⟩ := hmem
      classical
      let S : Finset (Fin n) := Finset.univ.filter fun i => Pierces (ω i) p0 v0
      have hSk : k ≤ S.card := by
        rw [← hpv0] at hk
        refine hk.trans_eq ?_
        dsimp [S]
        unfold linePiercings
        congr 1
      obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (lt_of_lt_of_le hk_pos hSk)
      obtain ⟨t0, _, ht0⟩ := (Finset.mem_filter.mp hi0).2
      let p : Space3 := p0 + t0 • v0
      let v : Space3 := ‖v0‖⁻¹ • v0
      have hpK1 : p ∈ K1 := by
        simp only [K1, Metric.mem_closedBall, dist_zero_right]
        calc ‖p‖ = ‖(p - (ω i0).1) + (ω i0).1‖ := by rw [sub_add_cancel]
          _ ≤ ‖p - (ω i0).1‖ + ‖(ω i0).1‖ := norm_add_le _ _
          _ ≤ 1 + (M : ℝ) := add_le_add ht0 (hBM' i0)
          _ = (M : ℝ) + 1 := by ring
      have hvK2 : v ∈ K2 := by
        simp only [K2, Metric.mem_sphere, dist_zero_right, v, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)
      refine ⟨⟨⟨p, hpK1⟩, ⟨v, hvK2⟩⟩, S, hSk, fun i hi => ?_⟩
      obtain ⟨s, hs1, hs2⟩ := (Finset.mem_filter.mp hi).2
      let t : ℝ := (s - t0) * ‖v0‖
      have hptv : p + t • v = p0 + s • v0 := by
        simp only [p, v, t, smul_smul]
        rw [mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), mul_one, sub_smul]; abel
      have htK3 : t ∈ K3 := by
        have hvn : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hvK2
        have htabs : |t| ≤ 2 * (M : ℝ) + 2 := by
          calc |t| = ‖t • v‖ := by rw [norm_smul, Real.norm_eq_abs, hvn, mul_one]
            _ = ‖(p + t • v - (ω i).1) - p + (ω i).1‖ := by congr 1; abel
            _ ≤ ‖p + t • v - (ω i).1‖ + ‖p‖ + ‖(ω i).1‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
            _ ≤ 1 + ((M : ℝ) + 1) + (M : ℝ) := by
                have hp_le : ‖p‖ ≤ (M : ℝ) + 1 := by simpa [K1, dist_zero_right] using hpK1
                have hs2' : ‖p + t • v - (ω i).1‖ ≤ 1 := by simpa [hptv] using hs2
                linarith [hBM' i]
            _ = 2 * (M : ℝ) + 2 := by ring
        exact abs_le.mp htabs
      exact ⟨⟨t, htK3⟩, by simpa [P, hptv] using And.intro hs1 hs2⟩
    · have hv_ne : pv.2.1 ≠ 0 := fun h => by
        have hv1 : ‖pv.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp pv.2.2
        simp [h] at hv1
      refine hSk.trans (le_trans ?_ (linePiercings_le_maxPiercings ω (p := pv.1.1) hv_ne))
      classical
      simp only [linePiercings]
      exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, let ⟨t, ht⟩ := hS i hi; ⟨t.1, ht⟩⟩
  rw [hSet_eq]; exact (hBM.inter hProj2).measurableSet

theorem OMA.solution : type_of% @OMA.S_mo_287933.main := by
  intro R hR
  have : IsProbabilityMeasure (diskMeasure R) := isProb_diskMeasure hR
  refine ⟨(diskMeasure R).real goodSet, diskMeasure_goodSet_pos hR, fun n => ?_⟩
  have : IsProbabilityMeasure (diskSystemMeasure R n) := by unfold diskSystemMeasure; infer_instance
  have hmeas_nat : Measurable (@maxPiercings n) := by
    refine measurable_to_nat fun ω₀ => ?_
    have hpre : (@maxPiercings n) ⁻¹' {maxPiercings ω₀} =
        {ω | maxPiercings ω₀ ≤ maxPiercings ω} \ {ω | maxPiercings ω₀ + 1 ≤ maxPiercings ω} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      omega
    rw [hpre]; exact (measurableSet_le_maxPiercings n _).diff (measurableSet_le_maxPiercings n _)
  have hint_max : Integrable (fun ω : Fin n → Space3 × UnitSphere => (@maxPiercings n ω : ℝ))
      (diskSystemMeasure R n) := by
    refine Integrable.of_bound (measurable_from_top.comp hmeas_nat).aestronglyMeasurable (n : ℝ) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (maxPiercings_le ω)
  have hint_ind : ∀ i : Fin n, Integrable (fun ω : Fin n → Space3 × UnitSphere =>
      Set.indicator goodSet (fun _ => (1 : ℝ)) (ω i)) (diskSystemMeasure R n) := fun i =>
    Integrable.of_bound
      (((integrable_const (1 : ℝ)).indicator isOpen_goodSet.measurableSet).aestronglyMeasurable.comp_measurable
        (measurable_pi_apply i)) 1
      (ae_of_all _ fun ω => by by_cases h : ω i ∈ goodSet <;> simp [h])
  refine ⟨?_, ?_⟩
  · have h_le : (fun ω : Fin n → Space3 × UnitSphere =>
        ∑ i : Fin n, Set.indicator goodSet (fun _ => (1 : ℝ)) (ω i)) ≤
        fun ω => (@maxPiercings n ω : ℝ) := fun ω => by
      have h1 : (∑ i : Fin n, Set.indicator goodSet (fun _ => (1 : ℝ)) (ω i)) ≤
          (linePiercings ω 0 e2 : ℝ) := by
        classical
        have hsum : (∑ i : Fin n, Set.indicator goodSet (fun _ => (1 : ℝ)) (ω i)) =
            ((Finset.univ.filter fun i => ω i ∈ goodSet).card : ℝ) := by
          rw [Finset.card_filter]; simp [Set.indicator_apply]
        rw [hsum]; norm_cast
        exact Finset.card_le_card fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, pierces_of_mem_goodSet (Finset.mem_filter.mp hi).2⟩
      exact h1.trans (Nat.cast_le.mpr (linePiercings_le_maxPiercings ω e2_ne_zero))
    have hmono := integral_mono (integrable_finsetSum _ fun i _ => hint_ind i) hint_max h_le
    have heq_sum : ∫ ω, (∑ i : Fin n, Set.indicator goodSet (fun _ => (1 : ℝ)) (ω i))
        ∂(diskSystemMeasure R n) = (diskMeasure R).real goodSet * (n : ℝ) := by
      rw [integral_finsetSum _ fun i _ => hint_ind i]
      have hi_eq : ∀ i : Fin n,
          ∫ ω, Set.indicator goodSet (fun _ => (1 : ℝ)) (ω i) ∂(diskSystemMeasure R n) =
            (diskMeasure R).real goodSet := fun i => by
        unfold diskSystemMeasure
        rw [integral_comp_eval
          ((integrable_const (1 : ℝ)).indicator isOpen_goodSet.measurableSet).aestronglyMeasurable]
        simp [integral_indicator isOpen_goodSet.measurableSet, measureReal_def]
      simp [hi_eq, mul_comm]
    linarith
  · calc ∫ ω, (@maxPiercings n ω : ℝ) ∂(diskSystemMeasure R n)
        ≤ ∫ _ : Fin n → Space3 × UnitSphere, (n : ℝ) ∂(diskSystemMeasure R n) :=
          integral_mono hint_max (integrable_const _) fun ω => Nat.cast_le.mpr (maxPiercings_le ω)
      _ = (n : ℝ) := by simp
