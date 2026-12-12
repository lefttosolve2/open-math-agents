import OMAStatements.S_mo_188476

-- Reduction mo-188476.R1 of Two questions about universally measurable sets
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_188476_R1

open MeasureTheory
open OMA.S_mo_188476

/-- An atomlessly universally null set that is nonmeagre. -/
def H1 : Prop :=
  ∃ A : Set ℝ, ¬ IsMeagre A ∧
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → (∀ x : ℝ, μ {x} = 0) → μ A = 0

/-- Nonmeagre sets with the Baire property have positive outer measure for
some atomless probability measure, for instance one supported on a Cantor subset. -/
def H2 : Prop :=
  ∀ A : Set ℝ, HasBaireProperty A → ¬ IsMeagre A →
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ x : ℝ, μ {x} = 0) ∧ 0 < μ A

theorem main : H1 → H2 → type_of% @OMA.S_mo_188476.main := by
  intro hNull hCategory
  obtain ⟨A, hNonmeagre, hA⟩ := hNull
  have hMeasurable : UniversallyMeasurable A := by
    intro μ hProbability
    let _ : IsProbabilityMeasure μ := hProbability
    let atoms : Set ℝ := {x | 0 < μ {x}}
    have hAtoms : atoms.Countable :=
      Measure.countable_meas_pos_of_disjoint_iUnion
        (As := fun x : ℝ => {x}) measurableSet_singleton
        (fun _ _ hxy => Set.disjoint_singleton.mpr hxy)
    have hAtomless : ∀ x : ℝ, (μ.restrict atomsᶜ) {x} = 0 := by
      intro x
      rw [Measure.restrict_apply (measurableSet_singleton x)]
      by_cases hx : μ {x} = 0
      · exact measure_mono_null Set.inter_subset_left hx
      · have hxAtom : x ∈ atoms := pos_iff_ne_zero.mpr hx
        have hEmpty : ({x} : Set ℝ) ∩ atomsᶜ = ∅ := by
          ext y
          simp [hxAtom]
        rw [hEmpty, measure_empty]
    have hNullRestrict := hA (μ.restrict atomsᶜ) inferInstance hAtomless
    rw [Measure.restrict_apply' hAtoms.measurableSet.compl] at hNullRestrict
    refine ⟨A ∩ atoms, (hAtoms.mono Set.inter_subset_right).measurableSet, ?_⟩
    have hSymmDiff : symmDiff A (A ∩ atoms) = A ∩ atomsᶜ := by
      ext x
      change (x ∈ A ∧ ¬ (x ∈ A ∧ x ∈ atoms) ∨ (x ∈ A ∧ x ∈ atoms) ∧ x ∉ A) ↔
        x ∈ A ∧ x ∉ atoms
      tauto
    rw [hSymmDiff]
    exact hNullRestrict
  have hNotBaire : ¬ HasBaireProperty A := by
    intro hBaire
    obtain ⟨μ, hProbability, hAtomless, hPositive⟩ := hCategory A hBaire hNonmeagre
    let _ : IsProbabilityMeasure μ := hProbability
    exact hPositive.ne' (hA μ inferInstance hAtomless)
  refine ⟨⟨A, hMeasurable, hNotBaire⟩, ⟨A, hMeasurable, ?_⟩⟩
  intro hUniversal
  exact hNotBaire (by simpa using hUniversal ℝ id continuous_id)

end OMA.R_mo_188476_R1
