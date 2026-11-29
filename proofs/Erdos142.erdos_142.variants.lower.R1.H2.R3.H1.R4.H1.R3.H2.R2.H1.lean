import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R3.H2.R2.H1
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2.H1 := by
  intro S a d M hd
  refine Finset.card_bij (fun j (_ : j ∈ (Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)) => a + d * j) ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_filter.mp hj
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨j, hj'.1, rfl⟩, hj'.2⟩
  · intro j1 hj1 j2 hj2 heq
    have : d * j1 = d * j2 := by omega
    exact Nat.eq_of_mul_eq_mul_left hd this
  · intro b hb
    have hb' := Finset.mem_inter.mp hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb'.1
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hb'.2⟩, rfl⟩

