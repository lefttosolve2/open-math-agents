import OMAStatements.S_mo_360554

open MeasureTheory
open scoped NNReal

namespace OMA.S_mo_360554

/-- The fibre inclusion `x ↦ ⟨k, x⟩` into the sigma type is a measurable embedding. -/
theorem sigmaMk_measurableEmbedding (k : ℕ) :
    MeasurableEmbedding (fun x : Fin k → ℝ => (⟨k, x⟩ : Config)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    simpa using h
  · intro s hs
    exact MeasurableSpace.measurableSet_iInf.mp hs k
  · intro s hs
    refine MeasurableSpace.measurableSet_iInf.mpr ?_
    intro j
    show MeasurableSet (Sigma.mk j ⁻¹' ((fun x : Fin k → ℝ => (⟨k, x⟩ : Config)) '' s))
    by_cases hjk : j = k
    · subst hjk
      convert hs using 1
      ext x
      simp
    · convert MeasurableSet.empty
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, _, hy⟩
      exact hjk (congrArg Sigma.fst hy).symm

end OMA.S_mo_360554

theorem OMA.solution : type_of% @OMA.S_mo_360554.main := by
  intro r T τ n _ _
  unfold OMA.S_mo_360554.scanMeasure
  rw [MeasureTheory.Measure.sum_apply_of_countable]
  refine tsum_congr fun k => ?_
  rw [MeasureTheory.Measure.smul_apply, smul_eq_mul,
    (OMA.S_mo_360554.sigmaMk_measurableEmbedding k).map_apply]
  rfl
