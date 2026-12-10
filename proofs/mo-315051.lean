import OMAStatements.S_mo_315051
import Mathlib

open OMA.S_mo_315051 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_315051.main := by
  intro K hc hn s hs
  have hpiece : ∀ i n : ℕ, @MeasurableSet ℝ (MeasurableSpace.generateFrom jordan)
      (s ∩ (K i ∩ Icc (-(n : ℝ)) n)) := by
    intro i n
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨(Metric.isBounded_Icc _ _).subset (inter_subset_right.trans inter_subset_right), ?_⟩
    have hcl : IsClosed (K i ∩ Icc (-(n : ℝ)) n) := (hc i).inter isClosed_Icc
    apply measure_mono_null (frontier_subset_closure.trans
      (closure_minimal inter_subset_right hcl))
    exact measure_mono_null inter_subset_left (hn i)
  have hs' : s = ⋃ i : ℕ, ⋃ n : ℕ, s ∩ (K i ∩ Icc (-(n : ℝ)) n) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hs hx)
      obtain ⟨n, hn'⟩ := exists_nat_ge |x|
      exact ⟨i, n, hx, hi, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    · rintro ⟨_, _, hx, _⟩
      exact hx
  rw [hs']
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun n => hpiece i n
