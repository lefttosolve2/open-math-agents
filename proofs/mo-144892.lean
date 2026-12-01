import OMAStatements.S_mo_144892

open MeasureTheory Set

private lemma dirac_regular {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (x : Y) :
    (Measure.dirac x).Regular := by
  haveI : IsFiniteMeasure (Measure.dirac x) := inferInstance
  have hOuter : ∀ ⦃s : Set Y⦄, MeasurableSet s → ∀ r > (Measure.dirac x) s,
      ∃ U ⊇ s, IsOpen U ∧ (Measure.dirac x) U < r := by
    intro s _ r hr
    by_cases hx : x ∈ s
    · refine ⟨Set.univ, Set.subset_univ s, isOpen_univ, ?_⟩
      simpa [Measure.dirac_apply' _ MeasurableSet.univ, hx] using hr
    · refine ⟨{x}ᶜ, fun y hy hxy => hx (hxy ▸ hy), isClosed_singleton.isOpen_compl, ?_⟩
      simpa [Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet, hx] using hr
  have hInner : (Measure.dirac x).InnerRegularWRT (fun s => IsCompact s) IsOpen := by
    intro U hU r hr
    by_cases hx : x ∈ U
    · refine ⟨{x}, Set.singleton_subset_iff.mpr hx, isCompact_singleton, ?_⟩
      simpa [Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ hU.measurableSet,
        Measure.dirac_apply' _ isClosed_singleton.measurableSet, hx] using hr
    · simp [Measure.dirac_apply' _ hU.measurableSet, hx] at hr
  exact { outerRegular := hOuter, innerRegular := hInner }

private lemma exists_countable_coords_of_isGδ {A : Type*} (K : Set (A → Bool))
    (hK : IsGδ K) (hx : (fun _ => true) ∈ K) :
    ∃ C : Set A, C.Countable ∧ ∀ y : A → Bool, (∀ a ∈ C, y a = true) → y ∈ K := by
  rw [isGδ_iff_eq_iInter_nat] at hK
  rcases hK with ⟨U, hU_open, hK_eq⟩
  have h_fin : ∀ n : ℕ, ∃ F : Finset A, ∀ y : A → Bool, (∀ a ∈ F, y a = true) → y ∈ U n := by
    intro n
    have hxn : (fun _ => true) ∈ U n := by
      have : (fun _ => true) ∈ ⋂ i, U i := hK_eq ▸ hx
      exact Set.mem_iInter.mp this n
    have hUn := hU_open n
    rw [isOpen_pi_iff] at hUn
    rcases hUn (fun _ => true) hxn with ⟨F, u, hu_mem, hu_sub⟩
    refine ⟨F, fun y hy => hu_sub ?_⟩
    intro a ha
    rw [hy a ha]
    exact (hu_mem a ha).2
  choose F hF using h_fin
  refine ⟨⋃ n : ℕ, (F n : Set A), Set.countable_iUnion (fun n => (F n).countable_toSet), ?_⟩
  intro y hy
  rw [hK_eq, Set.mem_iInter]
  intro n
  exact hF n y (fun a ha => hy a (Set.mem_iUnion.mpr ⟨n, ha⟩))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144892.main) := by
  intro hmain
  let A : Type := Set ℕ
  let X : A → Type := fun _ => Bool
  let μ : ∀ a : A, Measure (X a) := fun _ => Measure.dirac true
  have hμ : ∀ a : A, IsProbabilityMeasure (μ a) ∧ (μ a).Regular ∧
      OMA.S_mo_144892.UnifRegular (μ a) := by
    intro a
    refine ⟨inferInstance, dirac_regular true, ?_⟩
    refine ⟨{{true}}, Set.countable_singleton _, ?_, ?_⟩
    · rintro K rfl
      exact ⟨isCompact_singleton, (isOpen_discrete _).isGδ⟩
    · intro U hU
      by_cases ht : true ∈ U
      · apply le_antisymm
        · rw [Measure.dirac_apply' _ hU.measurableSet]
          simp only [Set.indicator_of_mem ht, Pi.one_apply]
          refine le_iSup_of_le {true} ?_
          refine le_iSup_of_le (Set.mem_singleton _) ?_
          refine le_iSup_of_le (Set.singleton_subset_iff.mpr ht) ?_
          simp [μ]
        · refine iSup₂_le fun K hK => iSup_le fun hKU => ?_
          exact measure_mono hKU
      · apply le_antisymm
        · rw [Measure.dirac_apply' _ hU.measurableSet]
          simp [Set.indicator_of_notMem ht]
        · refine iSup₂_le fun K hK => iSup_le fun hKU => ?_
          rw [Set.mem_singleton_iff] at hK
          subst hK
          exact False.elim (ht (hKU (Set.mem_singleton true)))
  letI : MeasurableSpace (∀ a : A, X a) := borel (∀ a : A, X a)
  haveI : BorelSpace (∀ a : A, X a) := ⟨rfl⟩
  let x₀ : ∀ a : A, X a := fun _ => true
  let ν : Measure (∀ a : A, X a) := Measure.dirac x₀
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hν_reg : ν.Regular := dirac_regular x₀
  have hν_prod : OMA.S_mo_144892.IsProductMeasure μ ν := by
    intro F B hB
    have hmeas : MeasurableSet ((F : Set A).pi B) := by
      have : (F : Set A).pi B = ⋂ a ∈ F, (fun y : A → Bool => y a) ⁻¹' B a := by
        ext y; simp [Set.mem_pi]
      rw [this]
      refine MeasurableSet.biInter F.countable_toSet fun a _ => ?_
      exact (isOpen_discrete (B a)).preimage (continuous_apply a) |>.measurableSet
    rw [Measure.dirac_apply' _ hmeas]
    by_cases h : ∀ a ∈ F, true ∈ B a
    · have hxF : x₀ ∈ (F : Set A).pi B := fun a ha => h a ha
      rw [Set.indicator_of_mem hxF, Pi.one_apply]
      symm
      apply Finset.prod_eq_one
      intro a ha
      rw [Measure.dirac_apply' _ (hB a ha), Set.indicator_of_mem (h a ha), Pi.one_apply]
    · push_neg at h
      rcases h with ⟨a, haF, haB⟩
      have hxF : x₀ ∉ (F : Set A).pi B := fun hx => haB (hx a haF)
      rw [Set.indicator_of_notMem hxF]
      symm
      apply Finset.prod_eq_zero haF
      rw [Measure.dirac_apply' _ (hB a haF), Set.indicator_of_notMem haB]
  have hUnif := hmain A X μ hμ ν hν_prob hν_reg hν_prod
  rcases hUnif with ⟨𝒜, h𝒜_count, h𝒜_prop, h𝒜_eq⟩
  let 𝒜' : Set (Set (A → Bool)) := {K ∈ 𝒜 | x₀ ∈ K}
  have h𝒜'_count : 𝒜'.Countable := h𝒜_count.mono (fun _ h => h.1)
  have hC : ∀ K : 𝒜', ∃ C : Set A, C.Countable ∧
      ∀ y : A → Bool, (∀ a ∈ C, y a = true) → y ∈ (K : Set (A → Bool)) := by
    rintro ⟨K, hK𝒜, hxK⟩
    exact exists_countable_coords_of_isGδ K (h𝒜_prop K hK𝒜).2 hxK
  choose C hC_count hC_sub using hC
  let Call : Set A := ⋃ K : 𝒜', C K
  haveI : Countable 𝒜' := h𝒜'_count.to_subtype
  have hCall_count : Call.Countable := Set.countable_iUnion hC_count
  have hnot_univ : Call ≠ Set.univ := by
    intro h
    have h_univ_count : (Set.univ : Set (Set ℕ)).Countable := h ▸ hCall_count
    haveI : Countable (Set ℕ) := Set.countable_univ_iff.mp h_univ_count
    rcases exists_surjective_nat (Set ℕ) with ⟨f, hf⟩
    let D : Set ℕ := {n | n ∉ f n}
    rcases hf D with ⟨n, hn⟩
    have hmem : n ∈ D ↔ n ∉ D := by
      change n ∉ f n ↔ n ∉ D
      rw [hn]
    exact iff_not_self hmem
  have hex : ∃ a₀ : A, a₀ ∉ Call := by
    by_contra h
    push Not at h
    exact hnot_univ (Set.eq_univ_of_forall h)
  rcases hex with ⟨a₀, ha₀⟩
  let U₀ : Set (A → Bool) := (fun y : A → Bool => y a₀) ⁻¹' {true}
  have hU₀_open : IsOpen U₀ :=
    (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply a₀)
  have hνU₀ : ν U₀ = 1 := by
    have hx₀U₀ : x₀ ∈ U₀ := rfl
    rw [Measure.dirac_apply' _ hU₀_open.measurableSet, Set.indicator_of_mem hx₀U₀, Pi.one_apply]
  have heq := h𝒜_eq U₀ hU₀_open
  rw [hνU₀] at heq
  have hexK : ∃ K ∈ 𝒜, K ⊆ U₀ ∧ x₀ ∈ K := by
    by_contra h
    push Not at h
    have hzero : (⨆ K ∈ 𝒜, ⨆ (_ : K ⊆ U₀), ν K) = 0 := by
      apply le_antisymm _ zero_le
      refine iSup₂_le fun K hK => iSup_le fun hKU => ?_
      have hxK : x₀ ∉ K := h K hK hKU
      have hKmeas : MeasurableSet K := (h𝒜_prop K hK).2.measurableSet
      rw [Measure.dirac_apply' _ hKmeas, Set.indicator_of_notMem hxK]
    rw [hzero] at heq
    exact one_ne_zero heq
  rcases hexK with ⟨K, hK𝒜, hKU₀, hxK⟩
  let y : A → Bool := Function.update x₀ a₀ false
  have hyK : y ∈ K := by
    apply hC_sub ⟨K, hK𝒜, hxK⟩
    intro a ha
    have hne : a ≠ a₀ := fun heq_a => ha₀ (Set.mem_iUnion.mpr ⟨⟨K, hK𝒜, hxK⟩, heq_a ▸ ha⟩)
    simp [y, hne, x₀]
  have hyU₀ : y ∈ U₀ := hKU₀ hyK
  have : y a₀ = true := hyU₀
  simp [y] at this
