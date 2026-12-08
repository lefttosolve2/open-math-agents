import OMAStatements.S_mo_315051

open OMA.S_mo_315051
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_315051.main := by
  intro K hc hn s hs
  have hp : ∀ i n : ℕ, @MeasurableSet ℝ
      (MeasurableSpace.generateFrom jordan)
      (s ∩ K i ∩ Set.Icc (-(n : ℝ)) (n : ℝ)) := by
    intro i n
    apply MeasurableSpace.measurableSet_generateFrom
    constructor
    · exact (isCompact_Icc : IsCompact (Set.Icc (-(n : ℝ)) (n : ℝ))).isBounded.subset
        (fun _ hx => hx.2)
    · apply measure_mono_null _ (hn i)
      intro x hx
      have hxc : x ∈ closure (s ∩ K i ∩ Set.Icc (-(n : ℝ)) (n : ℝ)) :=
        frontier_subset_closure hx
      exact closure_minimal (fun _ hy => hy.1.2) (hc i) hxc
  have hseq : s = ⋃ i : ℕ, ⋃ n : ℕ,
      s ∩ K i ∩ Set.Icc (-(n : ℝ)) (n : ℝ) := by
    ext x
    constructor
    · intro hxs
      rcases mem_iUnion.mp (hs hxs) with ⟨i, hxi⟩
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨n, ⟨⟨hxs, hxi⟩, ?_, ?_⟩⟩⟩
      · linarith [neg_abs_le x]
      · linarith [le_abs_self x]
    · intro hx
      rcases mem_iUnion.mp hx with ⟨i, hx⟩
      rcases mem_iUnion.mp hx with ⟨n, hx⟩
      exact hx.1.1
  rw [hseq]
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro n
  exact hp i n
