import OMAStatements.S_mo_315051

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_315051.main := by
  intro K hc hn s hs
  let A : ℕ → ℕ → Set ℝ := fun i m => s ∩ K i ∩ Set.Icc (-(m : ℝ)) m
  have hmem : ∀ i m, A i m ∈ OMA.S_mo_315051.jordan := by
    intro i m
    refine ⟨?_, ?_⟩
    · exact (Metric.isBounded_Icc (-(m : ℝ)) m).subset inter_subset_right
    · have hsub : frontier (A i m) ⊆ K i := by
        intro x hx
        have hcl : x ∈ closure (A i m) := hx.1
        have hsubK : A i m ⊆ K i := inter_subset_left.trans inter_subset_right
        exact (hc i).closure_subset_iff.mpr hsubK hcl
      exact measure_mono_null hsub (hn i)
  have heq : s = ⋃ i : ℕ, ⋃ m : ℕ, A i m := by
    ext x
    simp only [Set.mem_iUnion, A, Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hx)
      obtain ⟨m, hm⟩ := exists_nat_ge |x|
      obtain ⟨hm1, hm2⟩ := abs_le.mp hm
      exact ⟨i, m, ⟨hx, hi⟩, hm1, hm2⟩
    · rintro ⟨i, m, ⟨hx, _⟩, _⟩
      exact hx
  rw [heq]
  exact @MeasurableSet.iUnion ℝ ℕ (MeasurableSpace.generateFrom OMA.S_mo_315051.jordan) _ _ fun i =>
    @MeasurableSet.iUnion ℝ ℕ (MeasurableSpace.generateFrom OMA.S_mo_315051.jordan) _ _ fun m =>
      MeasurableSpace.measurableSet_generateFrom (hmem i m)
