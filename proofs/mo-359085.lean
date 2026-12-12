import OMAStatements.S_mo_359085
import Mathlib
-- Credit: @pankajarm

open MeasureTheory
open scoped ENNReal

namespace OMA.X359085

theorem var_singleton {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (T : ComplexMeasure X) (x : X) : T.variation {x} = ‖T {x}‖ₑ := by
  apply le_antisymm _ (VectorMeasure.enorm_measure_le_variation _ _)
  by_contra h
  push Not at h
  obtain ⟨P, hPs, hPd, hPm, hlt⟩ :=
    VectorMeasure.exists_lt_sum_of_lt_variation T (measurableSet_singleton x) h
  have : ∑ A ∈ P, ‖T A‖ₑ ≤ ∑ A ∈ ({{x}} : Finset (Set X)), ‖T A‖ₑ := by
    apply Finset.sum_le_sum_of_ne_zero
    intro A hA hne
    rcases Set.subset_singleton_iff_eq.1 (hPs A hA) with h0 | h1
    · exact absurd (by simp [h0]) hne
    · simp [h1]
  simp at this
  exact absurd hlt (not_lt.2 this)

theorem part1 : ∀ (X ι : Type*) [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype ι]
        (T : ι → ComplexMeasure X),
      let M := Measure.sum (fun i => (T i).variation)
      (∀ E : Set X, MeasurableSet E →
        (∀ i b, (T i).variation E ≤ b ↔
          ∀ P : Finset (Set X), (∀ A ∈ P, A ⊆ E) →
            (P : Set (Set X)).PairwiseDisjoint id → (∀ A ∈ P, MeasurableSet A) →
            ∑ A ∈ P, ‖T i A‖ₑ ≤ b) ∧
        M E = ∑ i, (T i).variation E ∧
        (M E = 0 ↔ ∀ i, ∀ A ⊆ E, MeasurableSet A → T i A = 0) ∧
        Measure.sum (fun i => ((T i).restrict E).variation) = M.restrict E) ∧
      (∀ x : X, (∀ i, (T i).variation {x} = ‖T i {x}‖ₑ) ∧
        M {x} = ∑ i, ‖T i {x}‖ₑ) := by
  intro X ι _ _ _ T M
  have hM : ∀ E, MeasurableSet E → M E = ∑ i, (T i).variation E := by
    intro E hE
    simp only [M, Measure.sum_apply _ hE, tsum_fintype]
  refine ⟨fun E hE => ⟨?_, hM E hE, ?_, ?_⟩, fun x => ⟨fun i => var_singleton _ x, ?_⟩⟩
  · intro i b
    constructor
    · intro hb P hP hd _
      exact (VectorMeasure.le_variation _ hE hP hd).trans hb
    · intro H
      by_contra h
      push Not at h
      obtain ⟨P, hPs, hPd, hPm, hlt⟩ := VectorMeasure.exists_lt_sum_of_lt_variation _ hE h
      exact absurd (H P hPs hPd hPm) (not_le.2 hlt)
  · rw [hM E hE, Finset.sum_eq_zero_iff]
    simp only [Finset.mem_univ, true_implies]
    exact forall_congr' fun i => by
      rw [VectorMeasure.variation_apply_eq_zero hE]
  · simp only [M]
    rw [Measure.restrict_sum _ hE]
    congr 1
    funext i
    exact VectorMeasure.variation_restrict hE
  · rw [hM _ (measurableSet_singleton x)]
    exact Finset.sum_congr rfl fun i _ => var_singleton _ x

theorem part2 : ∀ z : ℂ, ¬ ∃ f : ℂ → ℝ≥0∞,
      (VectorMeasure.dirac z (1 : ℂ)).variation = volume.withDensity f := by
  rintro z ⟨f, hf⟩
  have h1 := var_singleton (VectorMeasure.dirac z (1 : ℂ)) z
  rw [hf, withDensity_apply _ (measurableSet_singleton z),
    VectorMeasure.dirac_apply_of_mem (measurableSet_singleton z) rfl] at h1
  rw [Measure.restrict_eq_zero.2 (measure_singleton z)] at h1
  simp at h1

end OMA.X359085

theorem OMA.solution : type_of% @OMA.S_mo_359085.main :=
  ⟨OMA.X359085.part1, OMA.X359085.part2⟩
