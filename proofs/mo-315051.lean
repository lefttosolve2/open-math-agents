import OMAStatements.S_mo_315051
import Mathlib

open OMA.S_mo_315051 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_315051.main := by
  intro K hc hn s hs
  letI : MeasurableSpace ℝ := MeasurableSpace.generateFrom jordan
  have hcov : s = ⋃ i : ℕ, ⋃ m : ℕ, (s ∩ K i ∩ Set.Icc (-(m : ℝ)) (m : ℝ)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hx)
      obtain ⟨m, hm⟩ := exists_nat_ge |x|
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨m, ⟨hx, hi⟩, ?_⟩⟩
      exact abs_le.mp hm
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hi
      exact hm.1.1
  rw [hcov]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun m => ?_
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨(Metric.isBounded_Icc (-(m : ℝ)) (m : ℝ)).subset Set.inter_subset_right, ?_⟩
  have hsub : frontier (s ∩ K i ∩ Set.Icc (-(m : ℝ)) (m : ℝ)) ⊆ K i := by
    calc frontier (s ∩ K i ∩ Set.Icc (-(m : ℝ)) (m : ℝ))
        ⊆ closure (s ∩ K i ∩ Set.Icc (-(m : ℝ)) (m : ℝ)) := frontier_subset_closure
      _ ⊆ closure (K i) := closure_mono (Set.inter_subset_left.trans Set.inter_subset_right)
      _ = K i := (hc i).closure_eq
  exact measure_mono_null hsub (hn i)
