import OMAStatements.S_mo_359085
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace K1_359085

variable {X : Type*} [MeasurableSpace X]

theorem var_le_iff (μ : ComplexMeasure X) {E : Set X} (hE : MeasurableSet E) (b : ℝ≥0∞) :
    μ.variation E ≤ b ↔
      ∀ P : Finset (Set X), (∀ A ∈ P, A ⊆ E) →
        (P : Set (Set X)).PairwiseDisjoint id → (∀ A ∈ P, MeasurableSet A) →
        ∑ A ∈ P, ‖μ A‖ₑ ≤ b := by
  constructor
  · intro h P hsub hdisj _
    exact (VectorMeasure.le_variation μ hE hsub hdisj).trans h
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨P, hsub, hdisj, hmeas, hgt⟩ := VectorMeasure.exists_lt_sum_of_lt_variation μ hE hlt
    exact absurd (h P hsub hdisj hmeas) (not_le.mpr hgt)

theorem var_singleton [MeasurableSingletonClass X] (μ : ComplexMeasure X) (x : X) :
    μ.variation {x} = ‖μ {x}‖ₑ := by
  classical
  apply le_antisymm
  · rw [var_le_iff μ (measurableSet_singleton x)]
    intro P hsub _ _
    have h : ∀ A ∈ P, ‖μ A‖ₑ = if A = {x} then ‖μ {x}‖ₑ else 0 := by
      intro A hA
      rcases Set.subset_singleton_iff_eq.mp (hsub A hA) with h | h
      · subst h
        rw [if_neg (Set.singleton_ne_empty x).symm]
        simp
      · simp [h]
    rw [Finset.sum_congr rfl h]
    simp only [Finset.sum_ite_eq']
    split_ifs <;> simp
  · exact VectorMeasure.enorm_measure_le_variation μ {x}

end K1_359085

open K1_359085 in
theorem OMA.solution : type_of% @OMA.S_mo_359085.main := by
  refine ⟨?_, ?_⟩
  · intro X ι _ _ _ T
    dsimp only
    refine ⟨fun E hE => ⟨fun i b => var_le_iff (T i) hE b, ?_, ?_, ?_⟩,
      fun x => ⟨fun i => var_singleton (T i) x, ?_⟩⟩
    · rw [Measure.sum_apply _ hE, tsum_fintype]
    · rw [Measure.sum_apply _ hE, tsum_fintype, Finset.sum_eq_zero_iff]
      simp only [Finset.mem_univ, true_implies]
      exact forall_congr' fun i => VectorMeasure.variation_apply_eq_zero hE
    · rw [Measure.restrict_sum _ hE]
      congr 1
      funext i
      exact VectorMeasure.variation_restrict hE
    · rw [Measure.sum_apply _ (measurableSet_singleton x), tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => var_singleton (T i) x
  · rintro z ⟨f, hf⟩
    have h1 := congrArg (fun μ : Measure ℂ => μ {z}) hf
    simp only [VectorMeasure.variation_dirac] at h1
    rw [withDensity_apply _ (measurableSet_singleton z),
      setLIntegral_measure_zero _ _ (measure_singleton z)] at h1
    simp at h1
