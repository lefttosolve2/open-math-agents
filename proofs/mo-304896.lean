import OMAStatements.S_mo_304896

open MeasureTheory Set

private noncomputable def mix {X : Type*} [MeasurableSpace X] (x y : X)
    (t : ℝ) (ht : t ∈ Icc 0 1) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal t • Measure.dirac x + ENNReal.ofReal (1 - t) • Measure.dirac y, by
    constructor
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ht.1 (sub_nonneg.2 ht.2)]
    simp⟩

private theorem integral_mix {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (f : X → ℝ) (_hf : Measurable f) (x y : X) (t : ℝ) (ht : t ∈ Icc 0 1) :
    ∫ v, f v ∂(mix x y t ht : Measure X) = t * f x + (1 - t) * f y := by
  change ∫ v, f v ∂(ENNReal.ofReal t • Measure.dirac x +
      ENNReal.ofReal (1 - t) • Measure.dirac y) = _
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp))]
  simp [ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (sub_nonneg.2 ht.2)]

private theorem closed_positive_graph {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (f : X → ℝ) (hf : Measurable f) {y : X} (hy : f y < 0)
    (h : IsClosed {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0}) :
    IsClosed {p : X × ℝ | 0 ≤ p.2 ∧ f p.1 = p.2} := by
  let a := -f y
  have ha : 0 < a := neg_pos.2 hy
  let w : ℝ → ℝ := fun t => a / (a + max t 0)
  have hden (t : ℝ) : 0 < a + max t 0 :=
    add_pos_of_pos_of_nonneg ha (le_max_right _ _)
  have hw (t : ℝ) : w t ∈ Icc 0 1 :=
    ⟨div_nonneg ha.le (hden t).le,
      (div_le_one (hden t)).2 (le_add_of_nonneg_right (le_max_right _ _))⟩
  let F : X × ℝ → ProbabilityMeasure X := fun p => mix p.1 y (w p.2) (hw p.2)
  have hc : Continuous (fun p : X × ℝ => w p.2) :=
    continuous_const.div (continuous_const.add (continuous_snd.max continuous_const))
      (fun p => (hden p.2).ne')
  have hF : Continuous F := ProbabilityMeasure.continuous_iff_forall_continuous_integral.2
    (fun g => by
      simp only [F, integral_mix g g.continuous.measurable]
      exact (hc.mul (g.continuous.comp continuous_fst)).add
        ((continuous_const.sub hc).mul continuous_const))
  have heq : {p : X × ℝ | 0 ≤ p.2 ∧ f p.1 = p.2} =
      {p | 0 ≤ p.2} ∩ F ⁻¹' {μ | ∫ x, f x ∂(μ : Measure X) = 0} := by
    ext p
    change (0 ≤ p.2 ∧ f p.1 = p.2) ↔ (0 ≤ p.2 ∧ ∫ x, f x ∂(F p : Measure X) = 0)
    rw [and_congr_right_iff]
    intro hp
    rw [show F p = mix p.1 y (w p.2) (hw p.2) from rfl, integral_mix f hf]
    dsimp [w]
    rw [max_eq_left hp]
    have hne : a + p.2 ≠ 0 := (add_pos_of_pos_of_nonneg ha hp).ne'
    constructor <;> intro e
    · rw [e]
      field_simp [hne]
      dsimp [a]
      ring
    · field_simp [hne] at e
      dsimp [a] at e ha
      nlinarith
  rw [heq]
  exact (isClosed_le continuous_const continuous_snd).inter (h.preimage hF)

private theorem closed_of_nonneg {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : X → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : ∀ x, |f x| ≤ B) (hn : ∀ x, 0 ≤ f x)
    (hZ : IsClosed {x | f x = 0}) :
    IsClosed {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} := by
  classical
  let Z : Set X := {x | f x = 0}
  let g : C(X, ℝ) := if h : Z.Nonempty then
      ⟨fun x => Metric.infDist x Z, Metric.continuous_infDist_pt Z⟩ else 1
  have hg (x : X) : 0 ≤ g x := by
    dsimp [g]
    split <;> simp [Metric.infDist_nonneg]
  have hfg (x : X) : f x = 0 ↔ g x = 0 := by
    dsimp [g]
    split
    · exact hZ.mem_iff_infDist_zero ‹Z.Nonempty›
    · have hnz : f x ≠ 0 := fun hx => ‹¬ Z.Nonempty› ⟨x, hx⟩
      simp [hnz]
  have heq : {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} =
      {μ : ProbabilityMeasure X | ∫ x, g x ∂(μ : Measure X) = 0} := by
    ext μ
    change (∫ x, f x ∂(μ : Measure X)) = 0 ↔ (∫ x, g x ∂(μ : Measure X)) = 0
    have hi : Integrable f (μ : Measure X) :=
      (integrable_const B).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hB)
    rw [integral_eq_zero_iff_of_nonneg hn hi,
      integral_eq_zero_iff_of_nonneg hg (BoundedContinuousFunction.integrable _ (ContinuousMap.equivBoundedOfCompact _ _ g))]
    exact Filter.eventually_congr (Filter.Eventually.of_forall hfg)
  rw [heq]
  exact isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap g) continuous_const

theorem OMA.solution : type_of% @OMA.S_mo_304896.main := by
  intro X _ _ _ _ f hf hBound
  obtain ⟨B, hB⟩ := hBound
  let Z : (X → ℝ) → Set (ProbabilityMeasure X) :=
    fun g => {μ | ∫ x, g x ∂(μ : Measure X) = 0}
  have hNeg : Z (-f) = Z f := by
    ext μ
    simp [Z, integral_neg]
  constructor
  · intro h
    have hZero : IsClosed {x | f x = 0} := by
      let D : X → ProbabilityMeasure X := fun x => ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩
      have hD : Continuous D := ProbabilityMeasure.continuous_iff_forall_continuous_integral.2
        (fun g => by simpa [D, integral_dirac] using g.continuous)
      convert h.preimage hD using 1
      ext x
      change f x = 0 ↔ (∫ v, f v ∂Measure.dirac x) = 0
      rw [integral_dirac]
    by_cases hs : (∀ x, 0 ≤ f x) ∨ (∀ x, f x ≤ 0)
    · exact Or.inr ⟨hs, hZero⟩
    · push Not at hs
      obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := hs
      have hpos := closed_positive_graph f hf hy h
      have hn : IsClosed (Z (-f)) := by rw [hNeg]; exact h
      have hneg := closed_positive_graph (-f) hf.neg (neg_neg_of_pos hz) hn
      have hg : IsClosed {p : X × ℝ | f p.1 = p.2} := by
        have hc : Continuous (fun p : X × ℝ => (p.1, -p.2)) :=
          continuous_fst.prodMk continuous_snd.neg
        convert hpos.union (hneg.preimage hc) using 1
        ext p
        change f p.1 = p.2 ↔ (0 ≤ p.2 ∧ f p.1 = p.2) ∨
          (0 ≤ -p.2 ∧ -f p.1 = -p.2)
        constructor
        · intro hp
          rcases le_total 0 p.2 with h | h
          · exact Or.inl ⟨h, hp⟩
          · exact Or.inr ⟨neg_nonneg.2 h, congrArg Neg.neg hp⟩
        · rintro (⟨_, e⟩ | ⟨_, e⟩)
          · exact e
          · linarith
      left
      rw [continuous_iff_isClosed]
      intro s hs
      have hk : IsCompact (univ ×ˢ Icc (-B) B : Set (X × ℝ)) :=
        isCompact_univ.prod isCompact_Icc
      have hc : IsClosed ({p : X × ℝ | f p.1 = p.2} ∩ Prod.snd ⁻¹' s) :=
        hg.inter (hs.preimage continuous_snd)
      have hsub : {p : X × ℝ | f p.1 = p.2} ∩ Prod.snd ⁻¹' s ⊆
          univ ×ˢ Icc (-B) B := by
        rintro p ⟨e, _⟩
        change f p.1 = p.2 at e
        exact ⟨mem_univ _, e ▸ abs_le.1 (hB p.1)⟩
      have hi := ((hk.of_isClosed_subset hc hsub).image continuous_fst).isClosed
      convert hi using 1
      ext x
      change f x ∈ s ↔ ∃ p : X × ℝ, (f p.1 = p.2 ∧ p.2 ∈ s) ∧ p.1 = x
      constructor
      · exact fun hx => ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩
      · rintro ⟨⟨u, v⟩, ⟨e, hv⟩, rfl⟩
        simpa [e] using hv
  · rintro (hc | ⟨hs, hZ⟩)
    · exact isClosed_eq
        (ProbabilityMeasure.continuous_integral_continuousMap (⟨f, hc⟩ : C(X, ℝ)))
        continuous_const
    · rcases hs with hp | hn
      · exact closed_of_nonneg f hf B hB hp hZ
      · change IsClosed (Z f)
        rw [← hNeg]
        exact closed_of_nonneg (-f) hf.neg B (by simpa using hB)
          (fun x => neg_nonneg.2 (hn x)) (by simpa using hZ)
