import OMAStatements.S_mo_478468

open MeasureTheory Set

namespace OMA.S_mo_478468_Proof

private lemma part1 {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {I : Set (Set X)} (hmeas : ∀ s ∈ I, MeasurableSet s)
    (hx : ∃ x : X, ∀ s ∈ I, x ∉ s) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ s ∈ I, μ s = 0 := by
  obtain ⟨x, hx⟩ := hx
  refine ⟨Measure.dirac x, inferInstance, fun s hs => ?_⟩
  rw [Measure.dirac_apply' x (hmeas s hs)]
  simp [Set.indicator_of_notMem (hx s hs)]

private lemma part2 {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {I : Set (Set X)}
    (hμ : ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ s ∈ I, μ s = 0) :
    ∃ K : Set X, IsCompact K ∧ K ∉ I := by
  obtain ⟨μ, hprob, hnull⟩ := hμ
  have hlt : (0 : ENNReal) < μ Set.univ := by simp
  obtain ⟨K, -, hKcomp, hKpos⟩ :=
    MeasurableSet.exists_lt_isCompact_of_ne_top MeasurableSet.univ (measure_ne_top μ Set.univ) hlt
  refine ⟨K, hKcomp, fun hKI => ?_⟩
  rw [hnull K hKI] at hKpos
  exact lt_irrefl _ hKpos

private lemma part3 {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {I : Set (Set X)}
    (hmeas : ∀ s ∈ I, MeasurableSet s)
    (hf : ∃ f : unitInterval → X, Continuous f ∧ Function.Injective f ∧
      ∀ s ∈ I, (s ∩ Set.range f).Countable) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ s ∈ I, μ s = 0 := by
  obtain ⟨f, hf_cont, hf_inj, hf_cnt⟩ := hf
  let g : ℝ → X := fun t => f (Set.projIcc 0 1 zero_le_one t)
  have hg_cont : Continuous g := hf_cont.comp continuous_projIcc
  have hg_meas : Measurable g := hg_cont.measurable
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    simp [ν, Real.volume_Icc]
  refine ⟨Measure.map g ν, Measure.isProbabilityMeasure_map hg_meas.aemeasurable, fun s hs => ?_⟩
  rw [Measure.map_apply hg_meas (hmeas s hs)]
  simp only [ν, Measure.restrict_apply (hg_meas (hmeas s hs))]
  have hcnt : (g ⁻¹' s ∩ Icc (0 : ℝ) 1).Countable := by
    have : Countable ↥(s ∩ Set.range f) := hf_cnt s hs
    refine Function.Injective.countable (β := ↥(s ∩ Set.range f))
      (f := fun t : ↥(g ⁻¹' s ∩ Icc (0 : ℝ) 1) =>
        ⟨g t.1, t.2.1, Set.projIcc 0 1 zero_le_one t.1, rfl⟩) ?_
    intro a b hab
    have hg_eq : g a.1 = g b.1 := congrArg Subtype.val hab
    have hproj := hf_inj hg_eq
    have ha' : (Set.projIcc (0 : ℝ) 1 zero_le_one a.1 : ℝ) = a.1 :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one a.2.2)
    have hb' : (Set.projIcc (0 : ℝ) 1 zero_le_one b.1 : ℝ) = b.1 :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one b.2.2)
    exact Subtype.ext (by rw [← ha', ← hb', hproj])
  exact hcnt.measure_zero volume

private lemma part4 {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {I : Set (Set X)} (hmeas : ∀ s ∈ I, MeasurableSet s)
    (hunion : ∀ f : ℕ → Set X, (∀ n, f n ∈ I) → (⋃ n, f n) ∈ I)
    (hcof : ∃ f : ℕ → Set X, (∀ n, f n ∈ I) ∧ ∀ s ∈ I, ∃ n, s ⊆ f n) :
    (∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ s ∈ I, μ s = 0) ↔ Set.univ ∉ I := by
  obtain ⟨f, hf_mem, hf_cof⟩ := hcof
  constructor
  · rintro ⟨μ, hprob, hnull⟩ huniv
    have h1 : μ Set.univ = 1 := measure_univ
    rw [hnull Set.univ huniv] at h1
    exact zero_ne_one h1
  · intro huniv
    have hU : (⋃ n, f n) ∈ I := hunion f hf_mem
    have hne : (⋃ n, f n) ≠ Set.univ := fun heq => huniv (heq ▸ hU)
    have hnonempty : (⋃ n, f n)ᶜ.Nonempty := Set.nonempty_compl.mpr hne
    obtain ⟨x, hx⟩ := hnonempty
    refine part1 hmeas ⟨x, fun s hs hxs => hx ?_⟩
    obtain ⟨n, hsn⟩ := hf_cof s hs
    exact Set.mem_iUnion.mpr ⟨n, hsn hxs⟩

private lemma main_proof :
    ∀ (X : Type*) [TopologicalSpace X] [PolishSpace X]
      [MeasurableSpace X] [BorelSpace X] (I : Set (Set X)),
      (∀ s ∈ I, MeasurableSet s) →
      (∅ ∈ I) →
      (∀ s ∈ I, ∀ t, MeasurableSet t → t ⊆ s → t ∈ I) →
      (∀ f : ℕ → Set X, (∀ n, f n ∈ I) → (⋃ n, f n) ∈ I) →
      ((∃ x : X, ∀ s ∈ I, x ∉ s) →
        ∃ μ : Measure X, IsProbabilityMeasure μ ∧
          ∀ s ∈ I, μ s = 0) ∧
      ((∃ μ : Measure X, IsProbabilityMeasure μ ∧
          ∀ s ∈ I, μ s = 0) → ∃ K : Set X, IsCompact K ∧ K ∉ I) ∧
      ((∃ f : unitInterval → X, Continuous f ∧ Function.Injective f ∧
          ∀ s ∈ I, (s ∩ Set.range f).Countable) →
        ∃ μ : Measure X, IsProbabilityMeasure μ ∧
          ∀ s ∈ I, μ s = 0) ∧
      ((∃ f : ℕ → Set X, (∀ n, f n ∈ I) ∧
          ∀ s ∈ I, ∃ n, s ⊆ f n) →
        ((∃ μ : Measure X, IsProbabilityMeasure μ ∧
          ∀ s ∈ I, μ s = 0) ↔ Set.univ ∉ I)) := by
  intro X _ _ _ _ I hmeas _ _ hunion
  exact ⟨part1 hmeas, part2, part3 hmeas, part4 hmeas hunion⟩

end OMA.S_mo_478468_Proof

theorem OMA.solution : type_of% @OMA.S_mo_478468.main :=
  OMA.S_mo_478468_Proof.main_proof
