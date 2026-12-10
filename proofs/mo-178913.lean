import OMAStatements.S_mo_178913

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_178913.main := by
  intro n ι _ region f hconv
  have hc : Convex ℝ (⋂ i, region i) := convex_iInter hconv
  have hnull : NullMeasurableSet (⋂ i, region i) (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    hc.nullMeasurableSet (μ := volume)
  rw [← integral_indicator₀ hnull]
  congr 1
  funext x
  by_cases hx : x ∈ ⋂ i, region i
  · rw [Set.indicator_of_mem hx]
    have : ∀ i, x ∈ region i := Set.mem_iInter.1 hx
    rw [Finset.prod_eq_one (fun i _ => Set.indicator_of_mem (this i) _), one_mul]
  · rw [Set.indicator_of_notMem hx]
    obtain ⟨i, hi⟩ : ∃ i, x ∉ region i := by
      by_contra h
      push Not at h
      exact hx (Set.mem_iInter.2 h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _), zero_mul]
