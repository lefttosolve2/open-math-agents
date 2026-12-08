import OMAReductions.R_Green43_green_43_variants_range_N051_N052_linear_R1

open Green43

theorem OMA.solution : OMA.R_Green43_green_43_variants_range_N051_N052_linear_R1.H2 := by
  classical
  intro N a lo hi
  refine ⟨?_, fun p hp hlo hhi n hn hd => ?_⟩
  · unfold sievedSet
    first
      | exact Finset.filter_subset _ _
      | (intro x hx; exact (Finset.mem_filter.mp hx).1)
      | (intro x hx; simp only [Finset.mem_filter] at hx; exact hx.1)
  · unfold sievedSet
    first
      | exact Finset.mem_filter.mpr ⟨hn, p, hp, hlo, hhi, hd⟩
      | (simp only [Finset.mem_filter]; exact ⟨hn, p, hp, hlo, hhi, hd⟩)
      | (rw [Finset.mem_filter]; exact ⟨hn, p, hp, hlo, hhi, hd⟩)
