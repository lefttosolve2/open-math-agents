import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1

/-!
# Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R1.H2.R1.H2

A generic linear change of coordinates separates a finite set. For distinct `p, q ∈ S`, the values
`p 0 + t * p 1` and `q 0 + t * q 1` can agree for at most one `t`, namely
`(q 0 - p 0) / (p 1 - q 1)`; if `p 1 = q 1` they never agree, since then `p 0 ≠ q 0`. So pick `t`
outside the finite set of these values. Then, writing `u x = x 0 + t * x 1`, the values
`s * u p + p 1` and `s * u q + q 1` agree only for `s = (q 1 - p 1) / (u p - u q)`; pick `s` outside
that finite set too.
-/

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R1.H2.R1
-- Credit: @SulkBash

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1.H2 := by
  intro S
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image (fun pq : ℝ² × ℝ² => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image (fun pq : ℝ² × ℝ² =>
      (pq.2 1 - pq.1 1) / ((pq.1 0 + t * pq.1 1) - (pq.2 0 + t * pq.2 1))))
  refine ⟨t, s, fun p hp q hq hpq => ?_⟩
  have hmem : (p, q) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hp, hq⟩
  have h1 : p 0 + t * p 1 ≠ q 0 + t * q 1 := by
    intro h
    by_cases h11 : p 1 = q 1
    · apply hpq
      have h00 : p 0 = q 0 := by
        rw [h11] at h
        linarith
      ext i
      fin_cases i
      · exact h00
      · exact h11
    · apply ht
      refine Finset.mem_image.mpr ⟨(p, q), hmem, ?_⟩
      have hne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h11
      show (q 0 - p 0) / (p 1 - q 1) = t
      rw [div_eq_iff hne]
      linear_combination (-1 : ℝ) * h
  refine ⟨h1, fun h => hs (Finset.mem_image.mpr ⟨(p, q), hmem, ?_⟩)⟩
  have hne : (p 0 + t * p 1) - (q 0 + t * q 1) ≠ 0 := sub_ne_zero.mpr h1
  show (q 1 - p 1) / ((p 0 + t * p 1) - (q 0 + t * q 1)) = s
  rw [div_eq_iff hne]
  linear_combination (-1 : ℝ) * h
