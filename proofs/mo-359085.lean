import OMAStatements.S_mo_359085
import Mathlib

-- Problem: mo-359085
-- Upstream: https://mathoverflow.net/questions/359085
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory
open scoped ENNReal


namespace OMA.Aux_mo_359085

theorem variation_singleton {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : ComplexMeasure X) (x : X) : μ.variation {x} = ‖μ {x}‖ₑ := by
  refine le_antisymm ?_ (μ.enorm_measure_le_variation {x})
  calc
    μ.variation {x} ≤ (‖μ {x}‖ₑ • Measure.dirac x) {x} := by
      apply μ.variation_apply_le_of_forall_enorm_le (measurableSet_singleton x)
      intro A _ hA
      rcases Set.subset_singleton_iff_eq.mp hA with rfl | rfl <;> simp
    _ = ‖μ {x}‖ₑ := by simp

end OMA.Aux_mo_359085

theorem OMA.solution : type_of% @OMA.S_mo_359085.main := by
  classical
  constructor
  · intro X ι _ _ _ T
    dsimp only
    have mass (E : Set X) (hE : MeasurableSet E) :
        Measure.sum (fun i => (T i).variation) E = ∑ i, (T i).variation E := by
      rw [Measure.sum_apply _ hE, tsum_fintype]
    constructor
    · intro E hE
      refine ⟨?_, mass E hE, ?_, ?_⟩
      · intro i b
        constructor
        · intro hb P hP hDisj _
          exact ((T i).le_variation hE hP hDisj).trans hb
        · intro h
          apply le_of_not_gt
          intro hlt
          obtain ⟨P, hP, hDisj, hMeas, hSum⟩ :=
            (T i).exists_lt_sum_of_lt_variation hE hlt
          exact (not_lt_of_ge (h P hP hDisj hMeas)) hSum
      · rw [Measure.sum_apply_eq_zero' hE]
        exact forall_congr' fun i => (T i).variation_apply_eq_zero hE
      · rw [Measure.restrict_sum _ hE]
        simp only [VectorMeasure.variation_restrict hE]
    · intro x
      have hAtom (i : ι) := OMA.Aux_mo_359085.variation_singleton (T i) x
      exact ⟨hAtom, (mass {x} (measurableSet_singleton x)).trans (Finset.sum_congr rfl
        fun i _ => hAtom i)⟩
  · rintro z ⟨f, hf⟩
    have hNull : (volume.withDensity f) {z} = 0 :=
      (withDensity_absolutelyContinuous volume f) (by simp)
    rw [← hf] at hNull
    simp at hNull
