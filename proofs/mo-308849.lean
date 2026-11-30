import OMAStatements.S_mo_308849
import Mathlib

namespace OMA.P308849

open Set MeasureTheory OMA.S_mo_308849
open scoped ENNReal Function

lemma alg_meas {s : Set Ω} (h : Alg s) : MeasurableSet s := by
  induction h with
  | basic h => exact h.measurableSet
  | union _ _ ih1 ih2 => exact ih1.union ih2
  | diff _ _ ih1 ih2 => exact ih1.diff ih2

lemma setRing : IsSetRing {s : Set Ω | Alg s} where
  empty_mem := Alg.basic isOpen_empty
  union_mem := fun _ _ h1 h2 => Alg.union h1 h2
  sdiff_mem := fun _ _ h1 h2 => Alg.diff h1 h2

lemma gen_eq : (inferInstance : MeasurableSpace Ω) =
    MeasurableSpace.generateFrom {s : Set Ω | Alg s} := by
  apply le_antisymm
  · rw [BorelSpace.measurable_eq (α := Ω), borel]
    apply MeasurableSpace.generateFrom_mono
    intro s hs
    exact Alg.basic hs
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    exact alg_meas hs

lemma key (Q : AddContent ℝ≥0∞ {s : Set Ω | Alg s}) (hQ1 : Q univ = 1)
    (hσ : ∀ (f : ℕ → Set Ω), (∀ i, Alg (f i)) → Alg (⋃ i, f i) →
      Pairwise (Disjoint on f) → Q (⋃ i, f i) = ∑' i, Q (f i)) :
    ∃ p₀ : Event → ℝ, extensions Q = {p₀} := by
  have hsub : Q.IsSigmaSubadditive :=
    isSigmaSubadditive_of_addContent_iUnion_eq_tsum setRing hσ
  obtain ⟨μ, hμdef⟩ : ∃ μ : Measure Ω,
      μ = Q.measure setRing.isSetSemiring gen_eq.le hsub := ⟨_, rfl⟩
  have hμ : ∀ s, Alg s → μ s = Q s := fun s hs => by
    rw [hμdef]
    exact AddContent.measure_eq Q setRing.isSetSemiring gen_eq hsub hs
  have hμ1 : μ univ = 1 := by rw [hμ _ (Alg.basic isOpen_univ), hQ1]
  have : IsProbabilityMeasure μ := ⟨hμ1⟩
  refine ⟨fun s : Event => μ.real s.1, ?_⟩
  ext p
  simp only [mem_singleton_iff]
  constructor
  · rintro ⟨h0, h1, hadd, hQ⟩
    have mono : ∀ s t : Event, s.1 ⊆ t.1 → p s ≤ p t := by
      intro s t hst
      have h := hadd s ⟨t.1 \ s.1, t.2.diff s.2⟩ disjoint_sdiff_right
      have e : (⟨s.1 ∪ (t.1 \ s.1), s.2.union (t.2.diff s.2)⟩ : Event) = t :=
        Subtype.ext (union_sdiff_cancel hst)
      simp only [] at h
      rw [e] at h
      linarith [h0 ⟨t.1 \ s.1, t.2.diff s.2⟩]
    have upper : ∀ s : Event, p s ≤ μ.real s.1 := by
      intro s
      apply le_of_forall_pos_lt_add
      intro ε hε
      obtain ⟨U, hsU, hU, hlt⟩ := s.1.exists_isOpen_lt_add (μ := μ) (measure_ne_top μ _)
        (ε := ENNReal.ofReal ε) (by simpa using hε)
      have h1 := mono s ⟨U, hU.measurableSet⟩ hsU
      have h2 := hQ ⟨U, hU.measurableSet⟩ (Alg.basic hU)
      simp only [] at h2
      rw [← hμ U (Alg.basic hU)] at h2
      have h3 : (μ U).toReal < μ.real s.1 + ε := by
        have h4 : (μ U).toReal < (μ s.1 + ENNReal.ofReal ε).toReal :=
          (ENNReal.toReal_lt_toReal (measure_ne_top μ _) (by simp)).2 hlt
        rw [ENNReal.toReal_add (measure_ne_top μ _) (by simp),
          ENNReal.toReal_ofReal hε.le] at h4
        exact h4
      linarith
    funext s
    have hc := upper ⟨s.1ᶜ, s.2.compl⟩
    have hs := upper s
    have h := hadd s ⟨s.1ᶜ, s.2.compl⟩ disjoint_compl_right
    have e : (⟨s.1 ∪ s.1ᶜ, s.2.union s.2.compl⟩ : Event) = ⟨univ, MeasurableSet.univ⟩ :=
      Subtype.ext (union_compl_self _)
    simp only [] at h hc
    rw [e, h1] at h
    have hm : μ.real s.1 + μ.real s.1ᶜ = 1 := by
      rw [measureReal_add_measureReal_compl s.2]
      simp
    linarith
  · rintro rfl
    refine ⟨fun s => measureReal_nonneg, ?_, ?_, ?_⟩
    · simp
    · intro s t hd
      exact measureReal_union hd t.2
    · intro s hs
      simp only [Measure.real]
      rw [hμ _ hs]

end OMA.P308849

theorem OMA.solution : type_of% @OMA.S_mo_308849.main := by
  intro Q hQ1 hσ _
  obtain ⟨p₀, hp⟩ := OMA.P308849.key Q hQ1 hσ
  rw [hp, extremePoints_singleton, Set.ncard_singleton]
