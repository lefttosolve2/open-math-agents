import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1

open EuclideanGeometry 
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1.H2
  intro k a d M A hd hA t ht hap
  have hinj : Function.Injective (fun i : ℕ => a + d * i) := by
    intro x y h
    have h' : d * x = d * y := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left hd h'
  apply hA ((fun i : ℕ => a + d * i) '' t)
  · rintro _ ⟨i, hi, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp (ht hi))).2
  · obtain ⟨a', d', hcard, heq⟩ := hap
    refine ⟨a + d * a', d * d', ?_, ?_⟩
    · rw [← hcard]
      first
      | exact hinj.encard_image t
      | exact Function.Injective.encard_image hinj t
      | (change Set.encard _ = Set.encard _; exact hinj.encard_image t)
    · rw [heq]
      ext x
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by simp only [smul_eq_mul]; ring⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a' + n • d', ⟨n, hn, rfl⟩, by simp only [smul_eq_mul]; ring⟩
