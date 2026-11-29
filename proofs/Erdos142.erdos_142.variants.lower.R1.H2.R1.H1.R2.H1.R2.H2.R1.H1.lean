import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H1.R2.H2.R1.H1
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1.H1 := by
  intro S a q M hq
  refine Finset.card_bij (fun i (_ : i ∈ (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)) => a + (i - 1) * q) ?_ ?_ ?_
  · intro i hi
    have hi' := Finset.mem_filter.mp hi
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, hi'.1, rfl⟩, hi'.2⟩
  · intro i1 hi1 i2 hi2 heq
    have hmul : (i1 - 1) * q = (i2 - 1) * q := by omega
    have hsub : i1 - 1 = i2 - 1 := Nat.eq_of_mul_eq_mul_right hq hmul
    have h1 : 1 ≤ i1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi1).1).1
    have h2 : 1 ≤ i2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi2).1).1
    omega
  · intro b hb
    have hb' := Finset.mem_inter.mp hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb'.1
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hb'.2⟩, rfl⟩

