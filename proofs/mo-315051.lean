import OMAStatements.S_mo_315051
import Mathlib

-- Cut s into the countably many pieces s ∩ K i ∩ [-n, n]. Each piece is bounded, and its frontier
-- lies in its closure, which lies in the closed null set K i; so each piece is a Jordan set.

open OMA.S_mo_315051 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_315051.main := by
  intro K hc hn s hs
  have key : ∀ i (n : ℕ), @MeasurableSet ℝ (MeasurableSpace.generateFrom jordan)
      (s ∩ (K i ∩ Icc (-(n : ℝ)) n)) := by
    intro i n
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨(Metric.isBounded_Icc (-(n : ℝ)) n).subset fun x hx => hx.2.2, ?_⟩
    exact measure_mono_null
      (frontier_subset_closure.trans (closure_minimal (fun x hx => hx.2.1) (hc i))) (hn i)
  have hs_eq : s = ⋃ i, ⋃ n : ℕ, s ∩ (K i ∩ Icc (-(n : ℝ)) n) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hs hx)
      obtain ⟨n, hxn⟩ := exists_nat_ge |x|
      exact ⟨i, n, hx, hi, abs_le.1 hxn⟩
    · rintro ⟨i, n, hx, -⟩
      exact hx
  rw [hs_eq]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun n => key i n
