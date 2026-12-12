import OMAStatements.S_mo_368608

namespace OMA368608Proof

open OMA.S_mo_368608 MeasureTheory Set Function Topology Filter

private lemma finite_case {X : Type*} [MetricSpace X] [Nonempty X]
    [MeasurableSpace X] (μ : Measure X) [Finite X] :
    ∃ (p : X) (d : MetricSpace X), NullBallFrontiers μ d p := by
  refine ⟨Classical.arbitrary X, inferInstance, rfl, fun r _ => ?_⟩
  have hclosed : IsClosed (Metric.ball (Classical.arbitrary X) r) :=
    (Set.toFinite _).isClosed
  have hopen : IsOpen (Metric.ball (Classical.arbitrary X) r) := Metric.isOpen_ball
  have hfr : frontier (Metric.ball (Classical.arbitrary X) r) = ∅ := by
    rw [frontier, hclosed.closure_eq, hopen.interior_eq, Set.sdiff_self]
  rw [hfr, measure_empty]

private lemma orbit_injective_of_infinite {X : Type*} [MetricSpace X] [Infinite X]
    (T : X → X) (hmin : ∀ x, DenseRange fun n : ℕ => T^[n] x) (x : X) :
    Function.Injective (fun n : ℕ => T^[n] x) := by
  classical
  intro m n hmn
  by_contra hne
  wlog hlt : m < n generalizing m n
  · exact this hmn.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have hsub : Set.range (fun k : ℕ => T^[k] x) ⊆
      ((Finset.range n).image (fun j => T^[j] x) : Set X) := by
    rintro y ⟨k, rfl⟩
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    by_cases hk : k < n
    · exact ⟨k, hk, rfl⟩
    · have hpos : 0 < n - m := Nat.sub_pos_of_lt hlt
      let q := (k - m) / (n - m)
      let r := (k - m) % (n - m)
      have hr : m + r < n := by
        have := Nat.mod_lt (k - m) hpos
        omega
      have hk_eq : k = m + r + q * (n - m) := by
        have hdiv := Nat.div_add_mod (k - m) (n - m)
        have hmk : m ≤ k := le_trans (le_of_lt hlt) (le_of_not_gt hk)
        have hcomm : (n - m) * q = q * (n - m) := Nat.mul_comm _ _
        dsimp [q, r] at hcomm ⊢
        omega
      have hper : ∀ c : ℕ, T^[m + r + c * (n - m)] x = T^[m + r] x := by
        intro c
        induction c with
        | zero => simp
        | succ c ih =>
          have h1 : m + r + (c + 1) * (n - m) = (n - m) + (m + r + c * (n - m)) := by ring
          rw [h1, Function.iterate_add_apply, ih, ← Function.iterate_add_apply]
          have h2 : n - m + (m + r) = r + n := by omega
          have h3 : m + r = r + m := by omega
          dsimp only at hmn
          rw [h2, Function.iterate_add_apply, ← hmn, ← Function.iterate_add_apply, ← h3]
      refine ⟨m + r, hr, ?_⟩
      rw [hk_eq, hper q]
  have hfin : (Set.range (fun k : ℕ => T^[k] x)).Finite :=
    (Finset.finite_toSet _).subset hsub
  have huniv : Set.range (fun k : ℕ => T^[k] x) = Set.univ := by
    rw [← hfin.isClosed.closure_eq]
    exact (hmin x).closure_eq
  have : Finite X := Set.finite_univ_iff.mp (huniv ▸ hfin)
  exact not_finite X

private lemma no_atoms_of_infinite_minimal {X : Type*} [MetricSpace X] [Infinite X]
    [MeasurableSpace X] [BorelSpace X] (T : X → X)
    (hmin : ∀ x, DenseRange fun n : ℕ => T^[n] x)
    (μ : Measure X) [IsProbabilityMeasure μ] (hmp : MeasurePreserving T μ μ) (x : X) :
    μ {x} = 0 := by
  by_contra hne
  have hfin : μ {x} ≠ ⊤ := measure_ne_top μ {x}
  have hinj := orbit_injective_of_infinite T hmin x
  have hge : ∀ n : ℕ, μ {x} ≤ μ {T^[n] x} := by
    intro n
    have hmpn : MeasurePreserving (T^[n]) μ μ := hmp.iterate n
    rw [← hmpn.measure_preimage (MeasurableSet.singleton (T^[n] x)).nullMeasurableSet]
    exact measure_mono (fun y hy => by simp only [Set.mem_singleton_iff] at hy; simp [hy])
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (μ {x}).toReal)
  have hsum : (N : ENNReal) * μ {x} ≤ 1 := by
    calc (N : ENNReal) * μ {x}
        = ∑ _n ∈ Finset.range N, μ {x} := by simp
      _ ≤ ∑ n ∈ Finset.range N, μ {T^[n] x} := Finset.sum_le_sum (fun n _ => hge n)
      _ = μ (⋃ n ∈ Finset.range N, {T^[n] x}) := by
          symm
          apply measure_biUnion_finset
          · intro i _ j _ hij
            exact Set.disjoint_singleton.mpr (fun h => hij (hinj h))
          · intro n _
            exact MeasurableSet.singleton _
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hposR : 0 < (μ {x}).toReal := ENNReal.toReal_pos hne hfin
  have h1 : (1 : ℝ) < (N : ℝ) * (μ {x}).toReal := by
    rwa [div_lt_iff₀ hposR] at hN
  have hleR : (N : ℝ) * (μ {x}).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hsum
    simpa [ENNReal.toReal_mul] using this
  linarith

private lemma exists_radialMetric {X : Type*} [m0 : MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : X) (g : C(X, ℝ)) (hgp : g p = 0) (hg0 : ∀ x, 0 ≤ g x)
    (hnull : ∀ r : ℝ, μ {x | dist p x + g x = r} = 0) :
    ∃ d : MetricSpace X, NullBallFrontiers μ d p := by
  let f : X → ℝ := fun x => dist p x + g x
  let d : X → X → ℝ := fun x y => max |f x - f y| (min (f x + f y) (dist x y))
  have hf0 : ∀ x, 0 ≤ f x := fun x => add_nonneg dist_nonneg (hg0 x)
  have hfp : f p = 0 := by simp [f, hgp]
  have hd_self : ∀ x, d x x = 0 := by
    intro x
    have h1 : 0 ≤ f x + f x := add_nonneg (hf0 x) (hf0 x)
    simp [d, min_eq_right h1]
  have hd_comm : ∀ x y, d x y = d y x := by
    intro x y
    simp only [d, abs_sub_comm, add_comm (f x), dist_comm]
  have hd_tri : ∀ x y z, d x z ≤ d x y + d y z := by
    intro x y z
    apply max_le
    · calc |f x - f z| ≤ |f x - f y| + |f y - f z| := abs_sub_le _ _ _
        _ ≤ d x y + d y z := add_le_add (le_max_left _ _) (le_max_left _ _)
    · by_cases h1 : f x + f y ≤ dist x y
      · have hxy : f x + f y ≤ d x y := by
          calc f x + f y = min (f x + f y) (dist x y) := (min_eq_left h1).symm
            _ ≤ d x y := le_max_right _ _
        have hyz : f z - f y ≤ d y z := by
          have ha : -(f y - f z) ≤ |f y - f z| := neg_le_abs (f y - f z)
          have hb : |f y - f z| ≤ d y z := le_max_left _ _
          linarith
        calc min (f x + f z) (dist x z) ≤ f x + f z := min_le_left _ _
          _ = (f x + f y) + (f z - f y) := by ring
          _ ≤ d x y + d y z := add_le_add hxy hyz
      · by_cases h2 : f y + f z ≤ dist y z
        · have hyz : f y + f z ≤ d y z := by
            calc f y + f z = min (f y + f z) (dist y z) := (min_eq_left h2).symm
              _ ≤ d y z := le_max_right _ _
          have hxy : f x - f y ≤ d x y :=
            le_trans (le_abs_self (f x - f y)) (le_max_left _ _)
          calc min (f x + f z) (dist x z) ≤ f x + f z := min_le_left _ _
            _ = (f x - f y) + (f y + f z) := by ring
            _ ≤ d x y + d y z := add_le_add hxy hyz
        · have hxy : dist x y ≤ d x y := by
            calc dist x y = min (f x + f y) (dist x y) := (min_eq_right (le_of_not_ge h1)).symm
              _ ≤ d x y := le_max_right _ _
          have hyz : dist y z ≤ d y z := by
            calc dist y z = min (f y + f z) (dist y z) := (min_eq_right (le_of_not_ge h2)).symm
              _ ≤ d y z := le_max_right _ _
          calc min (f x + f z) (dist x z) ≤ dist x z := min_le_right _ _
            _ ≤ dist x y + dist y z := dist_triangle x y z
            _ ≤ d x y + d y z := add_le_add hxy hyz
  have hd_eq : ∀ x y, d x y = 0 → x = y := by
    intro x y hxy
    have hmin : min (f x + f y) (dist x y) ≤ 0 := le_trans (le_max_right _ _) (le_of_eq hxy)
    rcases min_le_iff.mp hmin with hsum | hdist
    · have hfx : f x = 0 := by linarith [hf0 x, hf0 y]
      have hfy : f y = 0 := by linarith [hf0 x, hf0 y]
      have hpx : dist p x = 0 := by linarith [dist_nonneg (x := p) (y := x), hg0 x]
      have hpy : dist p y = 0 := by linarith [dist_nonneg (x := p) (y := y), hg0 y]
      rw [← dist_eq_zero.mp hpx, ← dist_eq_zero.mp hpy]
    · exact dist_eq_zero.mp (le_antisymm hdist dist_nonneg)
  have hopen : ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, d x y < ε → y ∈ s := by
    intro s
    rw [Metric.isOpen_iff]
    constructor
    · intro hs x hx
      obtain ⟨δ, hδ, hsub⟩ := hs x hx
      by_cases hxp : x = p
      · refine ⟨δ, hδ, fun y hy => hsub ?_⟩
        rw [hxp] at hy ⊢
        have h1 : |f p - f y| < δ := lt_of_le_of_lt (le_max_left _ _) hy
        rw [hfp, zero_sub, abs_neg, abs_of_nonneg (hf0 y)] at h1
        have h2 : dist p y < δ := lt_of_le_of_lt (le_add_of_nonneg_right (hg0 y)) h1
        simpa [Metric.mem_ball, dist_comm] using h2
      · have hfx_pos : 0 < f x := by
          have : 0 < dist p x := dist_pos.mpr (Ne.symm hxp)
          linarith [hg0 x]
        refine ⟨min δ (f x), lt_min hδ hfx_pos, fun y hy => hsub ?_⟩
        have hmin : min (f x + f y) (dist x y) < min δ (f x) :=
          lt_of_le_of_lt (le_max_right _ _) hy
        have hnot : ¬ (f x + f y < min δ (f x)) := by
          linarith [min_le_right δ (f x), hf0 y]
        have hdist : dist x y < min δ (f x) := by
          rcases min_lt_iff.mp hmin with h | h
          · exact False.elim (hnot h)
          · exact h
        exact Metric.mem_ball.mpr (by rw [dist_comm]; exact lt_of_lt_of_le hdist (min_le_left _ _))
    · intro hs x hx
      obtain ⟨ε, hε, hsub⟩ := hs x hx
      have hf_cont : Continuous f := (continuous_const.dist continuous_id).add g.continuous
      obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt ε hε
      refine ⟨min δ ε, lt_min hδ hε, fun y hy => hsub y ?_⟩
      have hxy : dist x y < min δ ε := by simpa [Metric.mem_ball, dist_comm] using hy
      apply max_lt
      · have := hδf (by rw [dist_comm]; exact lt_of_lt_of_le hxy (min_le_left _ _))
        simpa [Real.dist_eq, abs_sub_comm] using this
      · exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le hxy (min_le_right _ _))
  have hf_cont : Continuous f := (continuous_const.dist continuous_id).add g.continuous
  refine ⟨MetricSpace.ofDistTopology d hd_self hd_comm hd_tri hopen hd_eq, rfl, fun r _ => ?_⟩
  have hd_p : ∀ x, d p x = f x := by
    intro x
    dsimp only [d]
    rw [hfp, zero_sub, zero_add, abs_neg, abs_of_nonneg (hf0 x),
      min_eq_right (le_add_of_nonneg_right (hg0 x)), max_eq_left (le_add_of_nonneg_right (hg0 x))]
  have hball_eq : @Metric.ball X
      (MetricSpace.ofDistTopology d hd_self hd_comm hd_tri hopen hd_eq).toPseudoMetricSpace p r =
      {x | f x < r} := by
    ext x
    change d x p < r ↔ f x < r
    rw [hd_comm, hd_p]
  have hsub : frontier (@Metric.ball X
      (MetricSpace.ofDistTopology d hd_self hd_comm hd_tri hopen hd_eq).toPseudoMetricSpace p r) ⊆
      {x | f x = r} := by
    rw [hball_eq, frontier]
    intro x hx
    have hle : f x ≤ r :=
      closure_minimal (fun y hy => le_of_lt hy) (isClosed_le hf_cont continuous_const) hx.1
    have hopen_f : IsOpen {y : X | f y < r} := isOpen_lt hf_cont continuous_const
    rw [hopen_f.interior_eq] at hx
    have hge : r ≤ f x := le_of_not_gt hx.2
    exact le_antisymm hle hge
  exact measure_mono_null hsub (hnull r)

private lemma perturb_step {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f φ : C(X, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Icc (0 : ℝ) δ,
      (μ.prod μ) {q : X × X | f q.1 + t * φ q.1 = f q.2 + t * φ q.2 ∧ φ q.1 ≠ φ q.2} = 0 := by
  let ν : Measure ℝ := volume.restrict (Set.Icc 0 δ)
  let π : Measure (X × X) := μ.prod μ
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    simp [ν, Real.volume_Icc]
  let S : Set (ℝ × (X × X)) :=
    {z | f z.2.1 + z.1 * φ z.2.1 = f z.2.2 + z.1 * φ z.2.2 ∧ φ z.2.1 ≠ φ z.2.2}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {z : ℝ × (X × X) | f z.2.1 + z.1 * φ z.2.1 = f z.2.2 + z.1 * φ z.2.2} :=
      isClosed_eq
        ((f.continuous.comp (continuous_fst.comp continuous_snd)).add
          (continuous_fst.mul (φ.continuous.comp (continuous_fst.comp continuous_snd))))
        ((f.continuous.comp (continuous_snd.comp continuous_snd)).add
          (continuous_fst.mul (φ.continuous.comp (continuous_snd.comp continuous_snd))))
        |>.measurableSet
    have h2 : MeasurableSet {z : ℝ × (X × X) | φ z.2.1 ≠ φ z.2.2} :=
      (isClosed_eq
        (φ.continuous.comp (continuous_fst.comp continuous_snd))
        (φ.continuous.comp (continuous_snd.comp continuous_snd))).isOpen_compl.measurableSet
    exact h1.inter h2
  have hprod_zero : (ν.prod π) S = 0 := by
    rw [Measure.prod_apply_symm hS_meas]
    have hslice : ∀ q : X × X, ν ((fun t => (t, q)) ⁻¹' S) = 0 := by
      intro q
      by_cases hφ : φ q.1 = φ q.2
      · have hemp : (fun t => (t, q)) ⁻¹' S = ∅ := by
          ext t; simp [S, hφ]
        rw [hemp, measure_empty]
      · have hsub : (fun t => (t, q)) ⁻¹' S ⊆ {(f q.2 - f q.1) / (φ q.1 - φ q.2)} := by
          intro t ht
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, S] at ht
          simp only [Set.mem_singleton_iff]
          have hne : φ q.1 - φ q.2 ≠ 0 := sub_ne_zero.mpr hφ
          apply eq_div_of_mul_eq hne
          linarith [ht.1]
        exact measure_mono_null hsub (by simp [ν])
    simp [hslice]
  rw [Measure.prod_apply hS_meas] at hprod_zero
  have hae : ∀ᵐ t ∂ν, π (Prod.mk t ⁻¹' S) = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS_meas)).mp hprod_zero
  have hae' : ∀ᵐ t ∂volume, t ∈ Set.Icc 0 δ → π (Prod.mk t ⁻¹' S) = 0 :=
    (ae_restrict_iff' measurableSet_Icc).mp hae
  have hpos_vol : volume (Set.Icc (0 : ℝ) δ) ≠ 0 := by
    rw [Real.volume_Icc, sub_zero]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hδ)
  have hne : (Set.Icc (0 : ℝ) δ ∩ {t | π (Prod.mk t ⁻¹' S) = 0}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Set.Icc (0 : ℝ) δ ⊆ {t | ¬ (t ∈ Set.Icc 0 δ → π (Prod.mk t ⁻¹' S) = 0)} := by
      intro t ht h
      have : t ∈ Set.Icc (0 : ℝ) δ ∩ {t | π (Prod.mk t ⁻¹' S) = 0} := ⟨ht, h ht⟩
      rw [hemp] at this
      exact this
    exact hpos_vol (measure_mono_null hsub hae')
  obtain ⟨t, ht_icc, ht_zero⟩ := hne
  exact ⟨t, ht_icc, ht_zero⟩

private lemma exists_good_g {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (hnoatom : ∀ x : X, μ {x} = 0) (p : X) :
    ∃ g : C(X, ℝ), g p = 0 ∧ (∀ x, 0 ≤ g x) ∧ ∀ r : ℝ, μ {x | dist p x + g x = r} = 0 := by
  let E : Set C(X, ℝ) := {g | g p = 0 ∧ ∀ x, 0 ≤ g x}
  have heval_cont : ∀ x : X, Continuous (fun g : C(X, ℝ) => g x) := by
    intro x
    rw [Metric.continuous_iff]
    intro g ε hε
    exact ⟨ε, hε, fun h hh => lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x) hh⟩
  have hE_closed : IsClosed E := by
    have h1 : IsClosed {g : C(X, ℝ) | g p = 0} :=
      isClosed_eq (heval_cont p) continuous_const
    have h2 : IsClosed {g : C(X, ℝ) | ∀ x, 0 ≤ g x} := by
      have : {g : C(X, ℝ) | ∀ x, 0 ≤ g x} = ⋂ x : X, {g : C(X, ℝ) | 0 ≤ g x} := by
        ext g; simp
      rw [this]
      exact isClosed_iInter (fun x => isClosed_le continuous_const (heval_cont x))
    exact h1.inter h2
  have hE_comp : CompleteSpace E := hE_closed.completeSpace_coe
  let U : ℕ → Set E := fun k =>
    {g | ∀ r : ℝ, μ {x | dist p x + g.1 x = r} < 1 / ((k : ENNReal) + 1)}
  have hU_open : ∀ k : ℕ, IsOpen (U k) := by
    intro k
    rw [Metric.isOpen_iff]
    intro g hg
    let f : X → ℝ := fun x => dist p x + g.1 x
    have hf_cont : Continuous f := (continuous_const.dist continuous_id).add g.1.continuous
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
    have hM0 : 0 ≤ M := le_trans (norm_nonneg (f p)) (hM p (Set.mem_univ p))
    have hfrange : ∀ x, f x ∈ Set.Icc (-M) M := by
      intro x
      have hx := hM x (Set.mem_univ x)
      rw [Real.norm_eq_abs, abs_le] at hx
      exact hx
    have hdelta : ∀ r : ℝ, ∃ δ : ℝ, 0 < δ ∧
        μ {x | |f x - r| ≤ 2 * δ} < 1 / ((k : ENNReal) + 1) := by
      intro r
      let S : ℕ → Set X := fun n => {x | |f x - r| ≤ 1 / ((n : ℝ) + 1)}
      have hS_meas : ∀ n, MeasurableSet (S n) := fun n =>
        (isClosed_le (hf_cont.sub continuous_const).abs continuous_const).measurableSet
      have hS_anti : Antitone S := by
        intro a b hab x hx
        simp only [S, Set.mem_ofPred_eq] at hx ⊢
        have hle : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
        exact le_trans hx hle
      have hS_inter : (⋂ n : ℕ, S n) = {x | f x = r} := by
        ext x
        simp only [Set.mem_iInter, S, Set.mem_ofPred_eq]
        constructor
        · intro h
          have h0 : |f x - r| ≤ 0 := by
            by_contra hpos
            push Not at hpos
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
            linarith [h n]
          exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
        · intro h n
          rw [h, sub_self, abs_zero]
          positivity
      have htend := tendsto_measure_iInter_atTop (fun n => (hS_meas n).nullMeasurableSet)
        hS_anti ⟨0, measure_ne_top μ _⟩
      rw [hS_inter] at htend
      have hlt : μ {x | f x = r} < 1 / ((k : ENNReal) + 1) := hg r
      obtain ⟨N, hN⟩ := (tendsto_order.mp htend).2 _ hlt |>.exists
      refine ⟨1 / (2 * ((N : ℝ) + 1)), by positivity, ?_⟩
      have heq : 2 * (1 / (2 * ((N : ℝ) + 1))) = 1 / ((N : ℝ) + 1) := by field_simp
      rw [heq]
      exact hN
    choose δ hδ_pos hδ_meas using hdelta
    let K : Set ℝ := Set.Icc (-M - 1) (M + 1)
    have hK_cov : K ⊆ ⋃ r ∈ K, Metric.ball r (δ r) := fun r hr =>
      Set.mem_biUnion hr (Metric.mem_ball_self (hδ_pos r))
    obtain ⟨F, hFK, hFfin, hFcov⟩ := isCompact_Icc.elim_finite_subcover_image
      (fun r _ => Metric.isOpen_ball) hK_cov
    let Fs : Finset ℝ := hFfin.toFinset
    have hFne : Fs.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0K : (0 : ℝ) ∈ K := ⟨by linarith, by linarith⟩
      obtain ⟨r₀, hr₀F, _⟩ := Set.mem_iUnion₂.mp (hFcov h0K)
      have : r₀ ∈ Fs := hFfin.mem_toFinset.mpr hr₀F
      rw [hemp] at this
      exact Finset.notMem_empty r₀ this
    let ε : ℝ := min 1 (Fs.inf' hFne δ)
    have hε_pos : 0 < ε := lt_min zero_lt_one ((Finset.lt_inf'_iff hFne).mpr (fun r _ => hδ_pos r))
    refine ⟨ε, hε_pos, fun h hh r => ?_⟩
    have hdist : ∀ x, |h.1 x - g.1 x| < ε := by
      intro x
      have h1 : dist (h.1 x) (g.1 x) ≤ dist h.1 g.1 := ContinuousMap.dist_apply_le_dist x
      have h2 : dist h.1 g.1 < ε := Metric.mem_ball.mp hh
      simpa [Real.dist_eq] using lt_of_le_of_lt h1 h2
    by_cases hrK : r ∈ K
    · obtain ⟨r₀, hr₀F, hr₀⟩ := Set.mem_iUnion₂.mp (hFcov hrK)
      have hsub : {x | dist p x + h.1 x = r} ⊆ {x | |f x - r₀| ≤ 2 * δ r₀} := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        have h1 : |f x - r| < ε := by
          have : f x - r = g.1 x - h.1 x := by dsimp [f]; linarith
          rw [this, abs_sub_comm]
          exact hdist x
        have h2 : |r - r₀| < δ r₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hr₀
        have h3 : ε ≤ δ r₀ :=
          le_trans (min_le_right _ _) (Finset.inf'_le δ (hFfin.mem_toFinset.mpr hr₀F))
        calc |f x - r₀| ≤ |f x - r| + |r - r₀| := abs_sub_le _ _ _
          _ ≤ ε + δ r₀ := by linarith
          _ ≤ 2 * δ r₀ := by linarith
      exact lt_of_le_of_lt (measure_mono hsub) (hδ_meas r₀)
    · have hemp : {x | dist p x + h.1 x = r} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hx
        have h1 := hfrange x
        have h2 := hdist x
        have hε1 : ε ≤ 1 := min_le_left _ _
        have : r ∈ K := by
          have habs : |r - f x| < 1 := by
            have : r - f x = h.1 x - g.1 x := by dsimp [f]; linarith
            rw [this]
            exact lt_of_lt_of_le h2 hε1
          rw [abs_lt] at habs
          exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        exact hrK this
      rw [hemp, measure_empty]
      exact ENNReal.div_pos one_ne_zero (by simp)
  have hU_dense : ∀ k : ℕ, Dense (U k) := by
    intro k
    rw [Metric.dense_iff]
    intro g ε hε
    let π : Measure (X × X) := μ.prod μ
    have hdiag : π {q : X × X | q.1 = q.2} = 0 := by
      have hmeas : MeasurableSet {q : X × X | q.1 = q.2} :=
        (isClosed_eq continuous_fst continuous_snd).measurableSet
      rw [Measure.prod_apply hmeas]
      have hslice : ∀ x : X, μ (Prod.mk x ⁻¹' {q : X × X | q.1 = q.2}) = 0 := by
        intro x
        have heq : Prod.mk x ⁻¹' {q : X × X | q.1 = q.2} = {x} := by
          ext y; simp [eq_comm]
        rw [heq]
        exact hnoatom x
      simp [hnoatom]
    let D : ℕ → Set (X × X) := fun n => {q | dist q.1 q.2 ≤ 1 / ((n : ℝ) + 1)}
    have hD_meas : ∀ n, MeasurableSet (D n) := fun n =>
      (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).measurableSet
    have hD_anti : Antitone D := by
      intro a b hab q hq
      simp only [D, Set.mem_ofPred_eq] at hq ⊢
      have hle : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
      exact le_trans hq hle
    have hD_inter : (⋂ n : ℕ, D n) = {q : X × X | q.1 = q.2} := by
      ext q
      simp only [Set.mem_iInter, D, Set.mem_ofPred_eq]
      constructor
      · intro h
        have h0 : dist q.1 q.2 ≤ 0 := by
          by_contra hpos
          push Not at hpos
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
          linarith [h n]
        exact dist_eq_zero.mp (le_antisymm h0 dist_nonneg)
      · intro h n
        rw [h, dist_self]
        positivity
    have hsq_pos : (0 : ENNReal) < (1 / ((k : ENNReal) + 1)) ^ 2 := by
      rw [sq]
      exact ENNReal.mul_pos (ne_of_gt (ENNReal.div_pos one_ne_zero (by simp)))
        (ne_of_gt (ENNReal.div_pos one_ne_zero (by simp)))
    have htendD := tendsto_measure_iInter_atTop (fun n => (hD_meas n).nullMeasurableSet)
      hD_anti ⟨0, measure_ne_top π _⟩
    rw [hD_inter, hdiag] at htendD
    obtain ⟨N, hN⟩ := (tendsto_order.mp htendD).2 _ hsq_pos |>.exists
    let ρ : ℝ := 1 / (2 * ((N : ℝ) + 1))
    have hρ_pos : 0 < ρ := by positivity
    let K : Set X := {x | ρ ≤ dist p x}
    have hK_comp : IsCompact K :=
      (isClosed_le continuous_const (continuous_const.dist continuous_id)).isCompact
    have hK_cov : K ⊆ ⋃ c ∈ K, Metric.ball c (ρ / 2) := fun c hc =>
      Set.mem_biUnion hc (Metric.mem_ball_self (half_pos hρ_pos))
    obtain ⟨F, hFK, hFfin, hFcov⟩ := hK_comp.elim_finite_subcover_image
      (fun c _ => Metric.isOpen_ball) hK_cov
    let Fs : Finset X := hFfin.toFinset
    let xs : List X := Fs.toList
    have hxsK : ∀ c ∈ xs, ρ ≤ dist p c := fun c hc =>
      hFK (hFfin.mem_toFinset.mp (Finset.mem_toList.mp hc))
    let φ : X → C(X, ℝ) := fun c =>
      ⟨fun x => max 0 (ρ / 2 - dist x c),
        continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))⟩
    have hφ_nonneg : ∀ c x, 0 ≤ φ c x := fun c x => le_max_left _ _
    have hφ_le : ∀ c x, φ c x ≤ ρ / 2 := fun c x => by
      dsimp [φ]
      exact max_le (le_of_lt (half_pos hρ_pos)) (by linarith [dist_nonneg (x := x) (y := c)])
    have hφ_p : ∀ c ∈ xs, φ c p = 0 := by
      intro c hc
      dsimp [φ]
      apply max_eq_left
      linarith [hxsK c hc]
    let δ : ℝ := ε / (((xs.length : ℝ) + 1) * (ρ + 1))
    have hδ_pos : 0 < δ := by positivity
    have hstep_list : ∀ (l : List X), (∀ c ∈ l, c ∈ xs) →
        ∃ h : E, (∀ x, |h.1 x - g.1 x| ≤ (l.length : ℝ) * (δ * (ρ / 2))) ∧
          π {q : X × X | dist p q.1 + h.1 q.1 = dist p q.2 + h.1 q.2 ∧
            ∃ c ∈ l, φ c q.1 ≠ φ c q.2} = 0 := by
      intro l hl
      induction l with
      | nil =>
        refine ⟨g, fun x => by simp, ?_⟩
        simp
      | cons c rest ih =>
        obtain ⟨h1, h1_dist, h1_null⟩ := ih (fun c' hc' => hl c' (List.mem_cons_of_mem c hc'))
        let f1 : C(X, ℝ) := ⟨fun x => dist p x + h1.1 x,
          (continuous_const.dist continuous_id).add h1.1.continuous⟩
        obtain ⟨t, ht_icc, ht_null⟩ := perturb_step μ f1 (φ c) hδ_pos
        have hc_xs : c ∈ xs := hl c (List.mem_cons_self)
        let h2_fun : C(X, ℝ) := h1.1 + t • φ c
        have h2_E : h2_fun ∈ E := by
          refine ⟨?_, fun x => ?_⟩
          · simp [h2_fun, h1.2.1, hφ_p c hc_xs]
          · simp only [h2_fun, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
            exact add_nonneg (h1.2.2 x) (mul_nonneg ht_icc.1 (hφ_nonneg c x))
        refine ⟨⟨h2_fun, h2_E⟩, ?_, ?_⟩
        · intro x
          have h1x := h1_dist x
          have htx : |t * φ c x| ≤ δ * (ρ / 2) := by
            rw [abs_of_nonneg (mul_nonneg ht_icc.1 (hφ_nonneg c x))]
            exact mul_le_mul ht_icc.2 (hφ_le c x) (hφ_nonneg c x) (le_of_lt hδ_pos)
          have hdiff : h2_fun x - g.1 x = (h1.1 x - g.1 x) + t * φ c x := by
            simp [h2_fun]; ring
          rw [hdiff]
          calc |(h1.1 x - g.1 x) + t * φ c x|
              ≤ |h1.1 x - g.1 x| + |t * φ c x| := abs_add_le _ _
            _ ≤ (rest.length : ℝ) * (δ * (ρ / 2)) + δ * (ρ / 2) := add_le_add h1x htx
            _ = ((List.cons c rest).length : ℝ) * (δ * (ρ / 2)) := by simp; ring
        · have hsub : {q : X × X | dist p q.1 + h2_fun q.1 = dist p q.2 + h2_fun q.2 ∧
              ∃ c' ∈ c :: rest, φ c' q.1 ≠ φ c' q.2} ⊆
              {q : X × X | f1 q.1 + t * φ c q.1 = f1 q.2 + t * φ c q.2 ∧ φ c q.1 ≠ φ c q.2} ∪
              {q : X × X | dist p q.1 + h1.1 q.1 = dist p q.2 + h1.1 q.2 ∧
                ∃ c' ∈ rest, φ c' q.1 ≠ φ c' q.2} := by
            intro q hq
            simp only [Set.mem_ofPred_eq, Set.mem_union] at hq ⊢
            have heq2 : f1 q.1 + t * φ c q.1 = f1 q.2 + t * φ c q.2 := by
              have := hq.1
              simp only [h2_fun, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at this
              dsimp [f1]
              linarith
            by_cases hφc : φ c q.1 = φ c q.2
            · right
              refine ⟨?_, ?_⟩
              · dsimp [f1] at heq2
                rw [hφc] at heq2
                linarith
              · obtain ⟨c', hc', hne'⟩ := hq.2
                rcases List.mem_cons.mp hc' with rfl | hmem
                · exact False.elim (hne' hφc)
                · exact ⟨c', hmem, hne'⟩
            · left
              exact ⟨heq2, hφc⟩
          exact measure_mono_null hsub (measure_union_null ht_null h1_null)
    obtain ⟨h, hh_dist, hh_null⟩ := hstep_list xs (fun _ hc => hc)
    have hmem_ball : h ∈ Metric.ball g ε := by
      rw [Metric.mem_ball]
      have hle : dist h.1 g.1 ≤ (xs.length : ℝ) * (δ * (ρ / 2)) := by
        rw [ContinuousMap.dist_le (by positivity)]
        intro x
        simpa [Real.dist_eq] using hh_dist x
      have hlt : (xs.length : ℝ) * (δ * (ρ / 2)) < ε := by
        have h1 : (xs.length : ℝ) * (ρ / 2) < ((xs.length : ℝ) + 1) * (ρ + 1) := by
          nlinarith [hρ_pos]
        have h2 : δ * (((xs.length : ℝ) + 1) * (ρ + 1)) = ε := by
          dsimp [δ]
          field_simp
        have h3 : (xs.length : ℝ) * (δ * (ρ / 2)) = δ * ((xs.length : ℝ) * (ρ / 2)) := by ring
        rw [h3, ← h2]
        exact mul_lt_mul_of_pos_left h1 hδ_pos
      exact lt_of_le_of_lt hle hlt
    have hmem_U : h ∈ U k := by
      intro r
      let A : Set X := {x | dist p x + h.1 x = r}
      have hsub : A ×ˢ A ⊆ D N ∪ {q : X × X | dist p q.1 + h.1 q.1 = dist p q.2 + h.1 q.2 ∧
          ∃ c ∈ xs, φ c q.1 ≠ φ c q.2} := by
        intro q hq
        simp only [Set.mem_prod, Set.mem_ofPred_eq, A] at hq
        by_cases hqD : q ∈ D N
        · exact Or.inl hqD
        · right
          refine ⟨hq.1.trans hq.2.symm, ?_⟩
          have hgt : 2 * ρ < dist q.1 q.2 := by
            simp only [D, Set.mem_ofPred_eq, not_le] at hqD
            have heq : 2 * ρ = 1 / ((N : ℝ) + 1) := by dsimp [ρ]; field_simp
            rwa [heq]
          have hcases : ρ ≤ dist p q.1 ∨ ρ ≤ dist p q.2 := by
            by_contra hboth
            push Not at hboth
            have htri := dist_triangle q.1 p q.2
            rw [dist_comm q.1 p] at htri
            linarith
          rcases hcases with h1 | h2
          · obtain ⟨c, hcF, hcball⟩ := Set.mem_iUnion₂.mp (hFcov h1)
            refine ⟨c, Finset.mem_toList.mpr (hFfin.mem_toFinset.mpr hcF), ?_⟩
            have hlt1 : dist q.1 c < ρ / 2 := Metric.mem_ball.mp hcball
            have hpos1 : 0 < φ c q.1 := lt_max_of_lt_right (by linarith)
            have hge2 : ρ / 2 ≤ dist q.2 c := by
              have := dist_triangle q.1 c q.2
              rw [dist_comm c q.2] at this
              linarith
            have hzero2 : φ c q.2 = 0 := max_eq_left (by linarith)
            linarith
          · obtain ⟨c, hcF, hcball⟩ := Set.mem_iUnion₂.mp (hFcov h2)
            refine ⟨c, Finset.mem_toList.mpr (hFfin.mem_toFinset.mpr hcF), ?_⟩
            have hlt2 : dist q.2 c < ρ / 2 := Metric.mem_ball.mp hcball
            have hpos2 : 0 < φ c q.2 := lt_max_of_lt_right (by linarith)
            have hge1 : ρ / 2 ≤ dist q.1 c := by
              have := dist_triangle q.1 c q.2
              rw [dist_comm c q.2] at this
              linarith
            have hzero1 : φ c q.1 = 0 := max_eq_left (by linarith)
            linarith
      have hmul_lt : μ A * μ A < (1 / ((k : ENNReal) + 1)) ^ 2 := by
        calc μ A * μ A = π (A ×ˢ A) := (Measure.prod_prod A A).symm
          _ ≤ π (D N ∪ {q : X × X | dist p q.1 + h.1 q.1 = dist p q.2 + h.1 q.2 ∧
                ∃ c ∈ xs, φ c q.1 ≠ φ c q.2}) := measure_mono hsub
          _ ≤ π (D N) + π {q : X × X | dist p q.1 + h.1 q.1 = dist p q.2 + h.1 q.2 ∧
                ∃ c ∈ xs, φ c q.1 ≠ φ c q.2} := measure_union_le _ _
          _ = π (D N) := by rw [hh_null, add_zero]
          _ < (1 / ((k : ENNReal) + 1)) ^ 2 := hN
      by_contra hge
      push Not at hge
      have : (1 / ((k : ENNReal) + 1)) ^ 2 ≤ μ A * μ A := by
        rw [sq]
        exact mul_le_mul' hge hge
      exact not_lt_of_ge this hmul_lt
    exact ⟨h, hmem_ball, hmem_U⟩
  have hdense_inter : Dense (⋂ k : ℕ, U k) :=
    dense_iInter_of_isOpen_nat hU_open hU_dense
  have hEne : Nonempty E := ⟨⟨0, by simp [E]⟩⟩
  obtain ⟨g, hg⟩ := hdense_inter.nonempty
  refine ⟨g.1, g.2.1, g.2.2, fun r => ?_⟩
  by_contra hne
  have hfin : μ {x | dist p x + g.1 x = r} ≠ ⊤ := measure_ne_top μ _
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hne hfin)
  have hlt := Set.mem_iInter.mp hg k r
  have hleR : (μ {x | dist p x + g.1 x = r}).toReal ≤ 1 / ((k : ℝ) + 1) := by
    have h1 := ENNReal.toReal_mono (by simp) (le_of_lt hlt)
    rw [ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_add (ENNReal.natCast_ne_top k) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one] at h1
    exact h1
  linarith

private lemma main_proof : type_of% @OMA.S_mo_368608.main := by
  intro X _ _ _ _ _ T _ hmin μ hprob hmp _
  by_cases hfin : Finite X
  · exact finite_case μ
  · have hinf : Infinite X := not_finite_iff_infinite.mp hfin
    let p : X := Classical.arbitrary X
    have hnoatom : ∀ x : X, μ {x} = 0 := no_atoms_of_infinite_minimal T hmin μ hmp
    obtain ⟨g, hgp, hg0, hnull⟩ := exists_good_g μ hnoatom p
    obtain ⟨d, hd⟩ := exists_radialMetric μ p g hgp hg0 hnull
    exact ⟨p, d, hd⟩

end OMA368608Proof

theorem OMA.solution : type_of% @OMA.S_mo_368608.main :=
  OMA368608Proof.main_proof
