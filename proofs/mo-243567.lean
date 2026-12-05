import OMAStatements.S_mo_243567
import Mathlib
open MeasureTheory ProbabilityTheory Set OMA.S_mo_243567

theorem OMA.solution : type_of% @OMA.S_mo_243567.main := by
  intro _ _ μ _ _ _ Q
  let A (R n : ℕ) : Set (ℕ → ℝ) := {y | ∑ i ∈ Finset.range n, (y i)^2 ≤ (R : ℝ)}
  have hm (R n : ℕ) : MeasurableSet (A R n) := by
    apply measurableSet_le _ measurable_const
    fun_prop
  have he : {y : ℕ → ℝ | Summable (fun i : ℕ => (y i)^2)} = ⋃ R, ⋂ n, A R n := by
    ext y
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨R,hR⟩ := exists_nat_ge (∑' i, (y i)^2)
      exact ⟨R, fun n => (h.sum_le_tsum (Finset.range n) (fun i _ => sq_nonneg (y i))).trans hR⟩
    · rintro ⟨R,hR⟩
      exact summable_of_sum_range_le (fun i => sq_nonneg (y i)) hR
  have hmono : Monotone (fun R => ⋂ n, A R n) := by
    intro R S hrs y hy
    exact mem_iInter.mpr fun n => (show ∑ i ∈ Finset.range n, (y i)^2 ≤ (R : ℝ) from mem_iInter.mp hy n).trans (by exact_mod_cast hrs)
  have hanti (R : ℕ) : Antitone (A R) := by
    intro n m hnm y hy
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) (fun i _ _ => sq_nonneg (y i))).trans hy
  have hQ := Q.continuous.measurable
  letI : IsProbabilityMeasure (μ.map Q) := Measure.isProbabilityMeasure_map hQ.aemeasurable
  rw [he, hmono.measure_iUnion]
  simp_rw [(hanti _).measure_iInter (fun n => (hm _ n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩, Measure.map_apply hQ (hm _ _)]
  rfl
