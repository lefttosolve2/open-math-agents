import OMAStatements.S_mo_87204

open MeasureTheory

namespace OMA.P_mo_87204

theorem approx_iff {X : Type} {m : MeasurableSpace X} (μ : Measure X) (S : Set X) :
    (∃ T : Set X, MeasurableSet T ∧ μ (symmDiff S T) = 0) ↔ NullMeasurableSet S μ := by
  constructor
  · rintro ⟨T, hT, h⟩
    exact ⟨T, hT, measure_symmDiff_eq_zero_iff.1 h⟩
  · rintro ⟨T, hT, h⟩
    exact ⟨T, hT, measure_symmDiff_eq_zero_iff.2 h⟩

theorem part1 (X : Type) [TopologicalSpace X] :
    ∃ m : MeasurableSpace X, ∀ S : Set X, MeasurableSet[m] S ↔ S ∈ OMA.S_mo_87204.UM X := by
  refine ⟨{ MeasurableSet' := fun S => S ∈ OMA.S_mo_87204.UM X,
            measurableSet_empty := ?_,
            measurableSet_compl := ?_,
            measurableSet_iUnion := ?_ }, fun S => Iff.rfl⟩
  · intro μ hμ
    letI := OMA.S_mo_87204.Ba X
    exact (approx_iff μ ∅).2 nullMeasurableSet_empty
  · intro s hs μ hμ
    letI := OMA.S_mo_87204.Ba X
    exact (approx_iff μ sᶜ).2 ((approx_iff μ s).1 (hs μ hμ)).compl
  · intro f hf μ hμ
    letI := OMA.S_mo_87204.Ba X
    exact (approx_iff μ _).2
      (NullMeasurableSet.iUnion fun i => (approx_iff μ (f i)).1 (hf i μ hμ))

theorem fst_meas (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    @Measurable (X × Y) X (OMA.S_mo_87204.Ba (X × Y)) (OMA.S_mo_87204.Ba X) Prod.fst := by
  refine @measurable_generateFrom (X × Y) X (OMA.S_mo_87204.Ba (X × Y))
    (OMA.S_mo_87204.Z X) Prod.fst ?_
  rintro s ⟨f, hf, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom ⟨f ∘ Prod.fst, hf.comp continuous_fst, rfl⟩

theorem snd_meas (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    @Measurable (X × Y) Y (OMA.S_mo_87204.Ba (X × Y)) (OMA.S_mo_87204.Ba Y) Prod.snd := by
  refine @measurable_generateFrom (X × Y) Y (OMA.S_mo_87204.Ba (X × Y))
    (OMA.S_mo_87204.Z Y) Prod.snd ?_
  rintro s ⟨f, hf, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom ⟨f ∘ Prod.snd, hf.comp continuous_snd, rfl⟩

theorem prod_mem (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (S₀ : Set X) (h₀ : S₀ ∈ OMA.S_mo_87204.UM X) (S₁ : Set Y) (h₁ : S₁ ∈ OMA.S_mo_87204.UM Y) :
    S₀ ×ˢ S₁ ∈ OMA.S_mo_87204.UM (X × Y) := by
  intro μ hμ
  have hf := fst_meas X Y
  have hs := snd_meas X Y
  letI mX : MeasurableSpace X := OMA.S_mo_87204.Ba X
  letI mY : MeasurableSpace Y := OMA.S_mo_87204.Ba Y
  letI mXY : MeasurableSpace (X × Y) := OMA.S_mo_87204.Ba (X × Y)
  haveI : IsProbabilityMeasure (μ.map Prod.fst) := Measure.isProbabilityMeasure_map hf.aemeasurable
  haveI : IsProbabilityMeasure (μ.map Prod.snd) := Measure.isProbabilityMeasure_map hs.aemeasurable
  obtain ⟨A₀, hA₀, e₀⟩ := h₀ (μ.map Prod.fst) inferInstance
  obtain ⟨A₁, hA₁, e₁⟩ := h₁ (μ.map Prod.snd) inferInstance
  obtain ⟨N₀, hN₀s, hN₀m, hN₀⟩ := exists_measurable_superset_of_null e₀
  obtain ⟨N₁, hN₁s, hN₁m, hN₁⟩ := exists_measurable_superset_of_null e₁
  rw [Measure.map_apply hf hN₀m] at hN₀
  rw [Measure.map_apply hs hN₁m] at hN₁
  refine ⟨A₀ ×ˢ A₁, ?_, ?_⟩
  · rw [Set.prod_eq]
    exact (hf hA₀).inter (hs hA₁)
  · apply measure_mono_null _ (measure_union_null hN₀ hN₁)
    intro p hp
    have h0 := @hN₀s p.1
    have h1 := @hN₁s p.2
    simp only [Set.mem_symmDiff, Set.mem_prod, Set.mem_union, Set.mem_preimage] at hp h0 h1 ⊢
    tauto

end OMA.P_mo_87204

theorem OMA.solution : type_of% @OMA.S_mo_87204.main := by
  refine ⟨fun X _ _ => OMA.P_mo_87204.part1 X, fun X Y _ _ _ _ => ⟨inferInstance, ?_⟩⟩
  intro S₀ h₀ S₁ h₁
  exact OMA.P_mo_87204.prod_mem X Y S₀ h₀ S₁ h₁
