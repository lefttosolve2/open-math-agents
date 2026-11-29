import OMAStatements.S_mo_235083

open OMA.S_mo_235083 Filter Topology Metric Set

def condSet {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (R δ ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ z, dist z x < ε → z ∈ Q) ∧ ∃ p : EuclideanSpace ℝ (Fin d), ‖p‖ ≤ R ∧
    ∀ y, dist y x < ε → f y ≤ f x + inner ℝ p (y - x) + δ * ‖y - x‖}

lemma isClosed_condSet {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsOpen Q) (hf : ContinuousOn f Q)
    (R δ ε : ℝ) : IsClosed (condSet f Q R δ ε) := by
  have hC : IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ z, dist z x < ε → z ∈ Q} := by
    have : {x : EuclideanSpace ℝ (Fin d) | ∀ z, dist z x < ε → z ∈ Q}
        = ⋂ z, {x | dist z x < ε → z ∈ Q} := by ext; simp
    rw [this]
    refine isClosed_iInter fun z => ?_
    by_cases hz : z ∈ Q
    · simp [hz]
    · have : {x : EuclideanSpace ℝ (Fin d) | dist z x < ε → z ∈ Q} = {x | ε ≤ dist z x} := by
        ext x; simp [hz]
      rw [this]
      exact isClosed_le continuous_const (continuous_const.dist continuous_id)
  by_cases hε : 0 < ε
  swap
  · have : condSet f Q R δ ε ⊆ {x | ∀ z, dist z x < ε → z ∈ Q} := fun x hx => hx.1
    -- if ε ≤ 0 the condition is vacuous on balls: the set is the whole space or empty-free
    have h2 : condSet f Q R δ ε = {x | ∃ p : EuclideanSpace ℝ (Fin d), ‖p‖ ≤ R} := by
      ext x
      simp only [condSet, mem_setOf_eq]
      constructor
      · rintro ⟨-, p, hp, -⟩; exact ⟨p, hp⟩
      · rintro ⟨p, hp⟩
        refine ⟨fun z hz => ?_, p, hp, fun y hy => ?_⟩
        · exact absurd hz (not_lt.2 (le_trans (not_lt.1 hε) dist_nonneg))
        · exact absurd hy (not_lt.2 (le_trans (not_lt.1 hε) dist_nonneg))
    rw [h2]
    by_cases hR : 0 ≤ R
    · have : {x : EuclideanSpace ℝ (Fin d) | ∃ p : EuclideanSpace ℝ (Fin d), ‖p‖ ≤ R} = univ := by
        ext x; simp only [mem_setOf_eq, mem_univ, iff_true]; exact ⟨0, by simpa using hR⟩
      rw [this]; exact isClosed_univ
    · have : {x : EuclideanSpace ℝ (Fin d) | ∃ p : EuclideanSpace ℝ (Fin d), ‖p‖ ≤ R} = ∅ := by
        ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨p, hp⟩; exact hR (le_trans (norm_nonneg _) hp)
      rw [this]; exact isClosed_empty
  apply IsSeqClosed.isClosed
  intro u x hu hx
  have hxC : x ∈ {x : EuclideanSpace ℝ (Fin d) | ∀ z, dist z x < ε → z ∈ Q} :=
    hC.mem_of_tendsto hx (Eventually.of_forall fun n => (hu n).1)
  have xQ : x ∈ Q := hxC x (by simpa using hε)
  choose p hpR hpI using fun n => (hu n).2
  obtain ⟨p0, hp0, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).tendsto_subseq
    (x := p) (fun n => by simpa using hpR n)
  refine ⟨hxC, p0, by simpa using hp0, ?_⟩
  intro y hy
  have hx' : Tendsto (fun k => u (φ k)) atTop (𝓝 x) := hx.comp hφ.tendsto_atTop
  have hev : ∀ᶠ k in atTop, dist y (u (φ k)) < ε := by
    have : Tendsto (fun k => dist y (u (φ k))) atTop (𝓝 (dist y x)) :=
      tendsto_const_nhds.dist hx'
    exact this.eventually (gt_mem_nhds hy)
  have hfc : ContinuousAt f x := hf.continuousAt (hQ.mem_nhds xQ)
  have h1 : Tendsto (fun k => f (u (φ k))) atTop (𝓝 (f x)) := hfc.tendsto.comp hx'
  have h2 : Tendsto (fun k => f (u (φ k)) + inner ℝ (p (φ k)) (y - u (φ k)) +
      δ * ‖y - u (φ k)‖) atTop (𝓝 (f x + inner ℝ p0 (y - x) + δ * ‖y - x‖)) := by
    refine (h1.add ?_).add ?_
    · exact hlim.inner (tendsto_const_nhds.sub hx')
    · exact ((tendsto_const_nhds.sub hx').norm).const_mul δ
  exact le_of_tendsto_of_tendsto tendsto_const_nhds h2
    (hev.mono fun k hk => hpI (φ k) y hk)

lemma L1 {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsOpen Q) {x : EuclideanSpace ℝ (Fin d)} (xQ : x ∈ Q)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ superdiff f Q x) :
    x ∈ ⋃ R : ℕ, ⋂ n : ℕ, ⋃ m : ℕ,
      condSet f Q (R : ℝ) (1 / ((n : ℝ) + 1)) (1 / ((m : ℝ) + 1)) := by
  refine mem_iUnion.2 ⟨⌈‖p‖⌉₊, mem_iInter.2 fun n => ?_⟩
  have h := hp (1 / ((n : ℝ) + 1)) (by positivity)
  rw [hQ.nhdsWithin_eq xQ] at h
  have hQ' : ∀ᶠ y in 𝓝 x, y ∈ Q := hQ.mem_nhds xQ
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h.and hQ')
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact mem_iUnion.2 ⟨m, fun z hz => (hball (hz.trans hm)).2, p, Nat.le_ceil _,
    fun y hy => (hball (hy.trans hm)).1⟩

lemma L2 {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsOpen Q) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ ⋃ R : ℕ, ⋂ n : ℕ, ⋃ m : ℕ,
      condSet f Q (R : ℝ) (1 / ((n : ℝ) + 1)) (1 / ((m : ℝ) + 1))) :
    x ∈ Q ∧ ∃ p, p ∈ superdiff f Q x := by
  obtain ⟨R, hR⟩ := mem_iUnion.1 hx
  have hR' := mem_iInter.1 hR
  choose m hm using fun n => mem_iUnion.1 (hR' n)
  have xQ : x ∈ Q := (hm 0).1 x (by simpa using (by positivity : (0:ℝ) < (m 0 : ℝ) + 1))
  refine ⟨xQ, ?_⟩
  choose p hpR hpI using fun n => (hm n).2
  obtain ⟨p0, hp0, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)).tendsto_subseq
    (x := p) (fun n => by simpa using hpR n)
  refine ⟨p0, fun δ hδ => ?_⟩
  rw [hQ.nhdsWithin_eq xQ]
  have e1 : ∀ᶠ k in atTop, ‖p (φ k) - p0‖ < δ / 2 := by
    filter_upwards [Metric.tendsto_nhds.1 hlim (δ / 2) (by positivity)] with k hk
    rwa [dist_eq_norm] at hk
  have e2 : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) < δ / 2 := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    exact this.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨k, hk1, hk2⟩ := (e1.and e2).exists
  filter_upwards [ball_mem_nhds x (show (0 : ℝ) < 1 / ((m (φ k) : ℝ) + 1) by positivity)] with y hy
  have h3 := hpI (φ k) y (by simpa using hy)
  have h4 : inner ℝ (p (φ k) - p0) (y - x) ≤ ‖p (φ k) - p0‖ * ‖y - x‖ := real_inner_le_norm _ _
  rw [inner_sub_left] at h4
  nlinarith [mul_le_mul_of_nonneg_right hk1.le (norm_nonneg (y - x)),
    mul_le_mul_of_nonneg_right hk2.le (norm_nonneg (y - x))]

lemma sing_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsOpen Q) : singularSet f Q = Q \ ⋃ R : ℕ, ⋂ n : ℕ, ⋃ m : ℕ,
      condSet f Q (R : ℝ) (1 / ((n : ℝ) + 1)) (1 / ((m : ℝ) + 1)) := by
  ext x
  simp only [singularSet, mem_diff, mem_setOf_eq]
  constructor
  · rintro ⟨xQ, hE⟩
    refine ⟨xQ, fun hU => ?_⟩
    obtain ⟨-, p, hp⟩ := L2 hQ hU
    rw [hE] at hp
    exact hp
  · rintro ⟨xQ, hU⟩
    refine ⟨xQ, ?_⟩
    ext p
    simp only [mem_empty_iff_false, iff_false]
    exact fun hp => hU (L1 hQ xQ hp)

theorem OMA.solution : type_of% @OMA.S_mo_235083.main := by
  intro d Q f hQ hf
  rw [sing_eq hQ]
  refine MeasurableSet.nullMeasurableSet (hQ.measurableSet.diff ?_)
  refine MeasurableSet.iUnion fun R => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => ?_
  exact (isClosed_condSet hQ hf _ _ _).measurableSet
