import OMAStatements.S_mo_506155
import Mathlib

noncomputable def OMA.railDist {X : Type*} [MetricSpace X] (p u v : X) : ℝ :=
  @ite ℝ (u = v) (Classical.propDecidable _) 0 (dist u p + dist v p)

theorem OMA.railDist_self {X : Type*} [MetricSpace X] (p u : X) : OMA.railDist p u u = 0 := by
  unfold OMA.railDist
  exact if_pos rfl

theorem OMA.railDist_ne {X : Type*} [MetricSpace X] (p : X) {u v : X} (h : u ≠ v) :
    OMA.railDist p u v = dist u p + dist v p := by
  unfold OMA.railDist
  exact if_neg h

theorem OMA.railDist_nonneg {X : Type*} [MetricSpace X] (p u v : X) :
    0 ≤ OMA.railDist p u v := by
  by_cases h : u = v
  · subst h
    rw [OMA.railDist_self]
  · rw [OMA.railDist_ne p h]
    positivity

theorem OMA.railDist_le {X : Type*} [MetricSpace X] (p u v : X) :
    OMA.railDist p u v ≤ dist u p + dist v p := by
  by_cases h : u = v
  · subst h
    rw [OMA.railDist_self]
    positivity
  · rw [OMA.railDist_ne p h]

theorem OMA.dist_le_railDist {X : Type*} [MetricSpace X] (p u v : X) :
    dist u v ≤ OMA.railDist p u v := by
  by_cases h : u = v
  · subst h
    rw [OMA.railDist_self, dist_self]
  · rw [OMA.railDist_ne p h]
    exact dist_triangle_right u v p

theorem OMA.railDist_comm {X : Type*} [MetricSpace X] (p u v : X) :
    OMA.railDist p u v = OMA.railDist p v u := by
  by_cases h : u = v
  · subst h
    rfl
  · rw [OMA.railDist_ne p h, OMA.railDist_ne p (Ne.symm h), add_comm]

theorem OMA.railDist_triangle {X : Type*} [MetricSpace X] (p u v w : X) :
    OMA.railDist p u w ≤ OMA.railDist p u v + OMA.railDist p v w := by
  by_cases huw : u = w
  · subst huw
    rw [OMA.railDist_self]
    exact add_nonneg (OMA.railDist_nonneg _ _ _) (OMA.railDist_nonneg _ _ _)
  · by_cases huv : u = v
    · subst huv
      rw [OMA.railDist_self, zero_add]
    · by_cases hvw : v = w
      · subst hvw
        rw [OMA.railDist_self, add_zero]
      · rw [OMA.railDist_ne p huw, OMA.railDist_ne p huv, OMA.railDist_ne p hvw]
        have h1 := dist_nonneg (x := v) (y := p)
        linarith

theorem OMA.railDist_eq_zero {X : Type*} [MetricSpace X] (p u v : X)
    (h : OMA.railDist p u v = 0) : u = v := by
  by_contra hne
  rw [OMA.railDist_ne p hne] at h
  have h1 := dist_nonneg (x := u) (y := p)
  have h2 := dist_nonneg (x := v) (y := p)
  have hu : dist u p = 0 := by linarith
  have hv : dist v p = 0 := by linarith
  exact hne ((dist_eq_zero.1 hu).trans (dist_eq_zero.1 hv).symm)

noncomputable abbrev OMA.railMetric {X : Type*} [MetricSpace X] (p : X) : MetricSpace X where
  dist := OMA.railDist p
  dist_self := OMA.railDist_self p
  dist_comm := OMA.railDist_comm p
  dist_triangle := OMA.railDist_triangle p
  eq_of_dist_eq_zero := fun {u v} h => OMA.railDist_eq_zero p u v h

theorem OMA.rail_complete {X : Type*} [MetricSpace X] (p : X) :
    @CompleteSpace X (OMA.railMetric p).toUniformSpace := by
  refine @Metric.complete_of_cauchySeq_tendsto X (OMA.railMetric p).toPseudoMetricSpace
    (fun u hu => ?_)
  rw [@Metric.cauchySeq_iff X ℕ (OMA.railMetric p).toPseudoMetricSpace _ _ u] at hu
  change ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, OMA.railDist p (u m) (u n) < ε at hu
  by_cases hconst : ∃ N, ∀ n ≥ N, u n = u N
  · obtain ⟨N, hN⟩ := hconst
    refine ⟨u N, ?_⟩
    rw [@Metric.tendsto_atTop X ℕ (OMA.railMetric p).toPseudoMetricSpace _ _ u (u N)]
    intro ε hε
    refine ⟨N, fun n hn => ?_⟩
    change OMA.railDist p (u n) (u N) < ε
    rw [hN n hn, OMA.railDist_self]
    exact hε
  · simp only [not_exists, not_forall] at hconst
    refine ⟨p, ?_⟩
    rw [@Metric.tendsto_atTop X ℕ (OMA.railMetric p).toPseudoMetricSpace _ _ u p]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn => ?_⟩
    change OMA.railDist p (u n) p < ε
    obtain ⟨n', hn', hne⟩ := hconst n
    have h1 := hN n' (le_trans hn hn') n hn
    rw [OMA.railDist_ne p hne] at h1
    have h2 := OMA.railDist_le p (u n) p
    rw [dist_self, add_zero] at h2
    have h3 := dist_nonneg (x := u n') (y := p)
    linarith

theorem OMA.rail_le {X : Type*} [MetricSpace X] (p : X) :
    (OMA.railMetric p).toUniformSpace.toTopologicalSpace ≤
      (inferInstance : TopologicalSpace X) := by
  refine continuous_id_iff_le.1 ?_
  refine (@Metric.continuous_iff X X (OMA.railMetric p).toPseudoMetricSpace _ id).2 ?_
  intro b ε hε
  refine ⟨ε, hε, fun a ha => ?_⟩
  change OMA.railDist p a b < ε at ha
  exact lt_of_le_of_lt (OMA.dist_le_railDist p a b) ha

theorem OMA.rail_isOpen {X : Type*} [MetricSpace X] (p : X) {q : X} (hq : q ≠ p) :
    @IsOpen X (OMA.railMetric p).toUniformSpace.toTopologicalSpace {q} := by
  refine (@Metric.isOpen_singleton_iff X (OMA.railMetric p).toPseudoMetricSpace q).2
    ⟨dist q p, dist_pos.2 hq, fun y hy => ?_⟩
  change OMA.railDist p y q < dist q p at hy
  by_contra hne
  rw [OMA.railDist_ne p hne] at hy
  have h1 := dist_nonneg (x := y) (y := p)
  linarith

theorem OMA.rail_contracting {X : Type*} [MetricSpace X] (p : X) (T : X → X) (k : NNReal)
    (hk : k < 1) (hp : T p = p) (hlip : ∀ u v, dist (T u) (T v) ≤ k * dist u v) :
    @ContractingWith X (OMA.railMetric p).toEMetricSpace k T := by
  refine ⟨hk, @LipschitzWith.of_dist_le_mul X X (OMA.railMetric p).toPseudoMetricSpace
    (OMA.railMetric p).toPseudoMetricSpace k T (fun u v => ?_)⟩
  change OMA.railDist p (T u) (T v) ≤ k * OMA.railDist p u v
  by_cases h : u = v
  · subst h
    simp [OMA.railDist_self]
  · rw [OMA.railDist_ne p h]
    have h1 := OMA.railDist_le p (T u) (T v)
    have h2 := hlip u p
    have h3 := hlip v p
    rw [hp] at h2 h3
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_506155.main := by
  intro a b y₀ hab f T k hT hk hlip
  have hne : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.2 hab⟩⟩
  have hcontr : ContractingWith k T := ⟨hk, LipschitzWith.of_dist_le_mul hlip⟩
  obtain ⟨p, hp⟩ : ∃ p, T p = p := ⟨_, hcontr.fixedPoint_isFixedPt⟩
  obtain ⟨q, hq⟩ := exists_ne p
  refine ⟨OMA.railMetric p, OMA.rail_complete p, ?_, OMA.rail_contracting p T k hk hp hlip⟩
  refine lt_of_le_of_ne (OMA.rail_le p) (fun heq => ?_)
  have h1 := OMA.rail_isOpen p hq
  rw [heq] at h1
  exact not_isOpen_singleton q h1
