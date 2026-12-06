import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R2
-- argument as in proofs/Erdos142.erdos_142.variants.lower.R10.H2.R1.H2.R1.H2.lean (identical hypothesis; the site page of that step shows no credited handle yet, so none is named here)
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R2.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R2.H2
  intro k a d M A hd hA t ht hap
  have hinj : Function.Injective (fun i : ℕ => a + d * i) := by
    intro x y h
    have h' : d * x = d * y := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left hd h'
  apply hA ((fun i : ℕ => a + d * i) '' t)
  · rintro _ ⟨i, hi, rfl⟩
    have := Finset.mem_filter.mp (Finset.mem_coe.mp (ht hi))
    exact Finset.mem_coe.mpr this.2
  · obtain ⟨a', d', hcard, heq⟩ := hap
    refine ⟨a + d * a', d * d', ?_, ?_⟩
    · rw [← hcard]
      change Set.encard _ = Set.encard _
      exact hinj.encard_image t
    · rw [heq]
      ext x
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by simp only [smul_eq_mul]; ring⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a' + n • d', ⟨n, hn, rfl⟩, by simp only [smul_eq_mul]; ring⟩
