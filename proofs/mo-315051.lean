import OMAStatements.S_mo_315051

open OMA.S_mo_315051 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_315051.main := by
  intro K hc hn s hs
  let piece (i n : ℕ) := (s ∩ K i) ∩ Icc (-(n:ℝ)) n
  have hcover : s = ⋃ i, ⋃ n, piece i n := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
      obtain ⟨n,hn⟩ := exists_nat_ge |x|
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨n,⟨⟨hx,hi⟩,abs_le.mp hn⟩⟩⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨n,hh⟩ := mem_iUnion.mp hi
      exact hh.1.1
  have hj (i n : ℕ) : piece i n ∈ jordan := by
    refine ⟨(isCompact_Icc : IsCompact (Icc (-(n:ℝ)) n)).isBounded.subset inter_subset_right,?_⟩
    have hsub : frontier (piece i n) ⊆ K i :=
      frontier_subset_closure.trans (closure_minimal (inter_subset_left.trans inter_subset_right) (hc i))
    exact le_antisymm ((measure_mono hsub).trans_eq (hn i)) bot_le
  rw [hcover]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun n =>
    MeasurableSpace.measurableSet_generateFrom (hj i n)