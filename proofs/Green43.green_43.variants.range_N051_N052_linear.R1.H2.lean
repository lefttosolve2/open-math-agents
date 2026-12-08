import OMAReductions.R_Green43_green_43_variants_range_N051_N052_linear_R1

/-! The sieved set lies in `[1, N]` and contains each selected residue class there. -/

open Green43

/-- Both facts are immediate from the definition of `sievedSet` as a filter of `[1, N]`. -/
theorem OMA.solution : OMA.R_Green43_green_43_variants_range_N051_N052_linear_R1.H2 := by
  classical
  intro N a lo hi
  refine ⟨?_, fun p hp hlo hhi n hn hdiv => ?_⟩
  · unfold sievedSet
    exact Finset.filter_subset _ _
  · unfold sievedSet
    exact Finset.mem_filter.mpr ⟨hn, p, hp, hlo, hhi, hdiv⟩
