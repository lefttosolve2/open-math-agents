import OMAStatements.S_mo_359085

open MeasureTheory
open scoped ENNReal

private theorem lower {Y : Type*} [MeasurableSpace Y] (μ : ComplexMeasure Y)
      (E : Set Y) (hE : MeasurableSet E) : ‖μ E‖ₑ ≤ μ.variation E := by
    classical
    simpa using μ.le_variation hE (P := {E}) (by simp) (by simp)

theorem OMA.solution : type_of% @OMA.S_mo_359085.main := by
  constructor
  · intro X ι m hX fi T
    dsimp only
    constructor
    · intro E hE
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i b
        constructor
        · exact fun h P hs hd _ => ((T i).le_variation hE hs hd).trans h
        · intro h
          by_contra! hb
          obtain ⟨P, hs, hd, hm, hp⟩ := (T i).exists_lt_sum_of_lt_variation hE hb
          exact hp.not_ge (h P hs hd hm)
      · rw [Measure.sum_apply _ hE, tsum_fintype]
      · rw [Measure.sum_apply _ hE, ENNReal.tsum_eq_zero]
        exact forall_congr' fun i => VectorMeasure.variation_apply_eq_zero hE
      · ext A hA
        simp only [Measure.sum_apply _ hA, VectorMeasure.variation_restrict hE,
          Measure.restrict_apply hA, Measure.sum_apply _ (hA.inter hE)]
    · intro x
      have hx : MeasurableSet ({x} : Set X) := measurableSet_singleton x
      have atom : ∀ i, (T i).variation {x} = ‖T i {x}‖ₑ := by
        intro i
        classical
        refine le_antisymm ?_ (lower (T i) _ hx)
        by_contra! h
        obtain ⟨P, hs, _, _, hp⟩ := (T i).exists_lt_sum_of_lt_variation hx h
        have hz : ∀ A ∈ P, A ≠ {x} → ‖T i A‖ₑ = 0 := by
          intro A hA hn
          have he := (Set.subset_singleton_iff_eq.mp (hs A hA)).resolve_right hn
          simp [he]
        by_cases hm : ({x} : Set X) ∈ P
        · rw [Finset.sum_eq_single_of_mem _ hm hz] at hp
          exact lt_irrefl _ hp
        · rw [Finset.sum_eq_zero (fun A hA => hz A hA (by rintro rfl; contradiction))] at hp
          exact (not_lt_of_ge zero_le) hp
      exact ⟨atom, by rw [Measure.sum_apply _ hx, tsum_fintype]; simp only [atom]⟩
  · rintro z ⟨f, hf⟩
    have hz := withDensity_absolutelyContinuous volume f (show volume {z} = 0 by simp)
    rw [← hf] at hz
    have h := lower (VectorMeasure.dirac z (1 : ℂ)) {z} (measurableSet_singleton z)
    rw [hz] at h
    simp at h
