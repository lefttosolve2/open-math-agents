import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1
  intro S a q M hq
  have hinj : Set.InjOn (fun i => a + (i - 1) * q) ↑(Finset.Icc 1 M) := by
    intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    have h1 : (i - 1) * q = (j - 1) * q := Nat.add_left_cancel hij
    have h2 : i - 1 = j - 1 := Nat.eq_of_mul_eq_mul_right hq h1
    omega
  have himg : ((Finset.Icc 1 M).image (fun i => a + (i - 1) * q)) ∩ S
      = ((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).image (fun i => a + (i - 1) * q) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hx⟩; exact ⟨i, ⟨hi, hx⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hx⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hx⟩
  rw [himg, Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]

end ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.leaf
