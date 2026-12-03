import OMAReductions.R_Erdos101_erdos_101_R6_H2_R4_H2_R1
open EuclideanGeometry Finset
noncomputable abbrev g (B : Finset ℝ²) (q : ℝ²) := (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R4_H2_R1.H1 := by
  intro A Q B D _ hcap hsum
  have hfib : ∑ q ∈ Q, g B q = ∑ k ∈ range 5, (Q.filter (fun q => g B q = k)).card * k := by
    rw [← sum_fiberwise_of_maps_to (s := Q) (t := range 5) (g := fun q => g B q)
      (fun q hq => mem_range.mpr (Nat.lt_succ_of_le (hcap q hq)))]
    apply sum_congr rfl
    intro k _
    exact sum_const_nat (fun q hq => (mem_filter.mp hq).2)
  simp only [sum_range_succ, sum_range_zero] at hfib
  rw [hfib] at hsum
  by_cases h1 : B.card * D ≤ 4 * (1 * (Q.filter (fun q => g B q = 1)).card)
  · exact ⟨1, _, le_refl _, by decide, filter_subset _ _, h1,
      fun q hq => (mem_filter.mp hq).2⟩
  by_cases h2 : B.card * D ≤ 4 * (2 * (Q.filter (fun q => g B q = 2)).card)
  · exact ⟨2, _, by decide, by decide, filter_subset _ _, h2,
      fun q hq => (mem_filter.mp hq).2⟩
  by_cases h3 : B.card * D ≤ 4 * (3 * (Q.filter (fun q => g B q = 3)).card)
  · exact ⟨3, _, by decide, by decide, filter_subset _ _, h3,
      fun q hq => (mem_filter.mp hq).2⟩
  refine ⟨4, _, by decide, le_refl _, filter_subset _ _, ?_,
    fun q hq => (mem_filter.mp hq).2⟩
  unfold g at *
  omega
