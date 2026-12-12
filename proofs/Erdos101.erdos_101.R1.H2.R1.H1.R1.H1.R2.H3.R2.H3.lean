import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R2
open Finset
-- Step Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R2.H3.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R2.H3.R2
-- Credit: @dogaozden
namespace ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R2_H3
open EuclideanGeometry 
open scoped BigOperators Classical
theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R2.H3 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R2.H3
  intro S T' hinj p
  have hinj' : Set.InjOn (fun t : S × S × S => t.2.1) ↑(T'.filter (fun t => t.1 = p)) := by
    intro t ht t' ht' h
    have hts := mem_filter.mp (mem_coe.mp ht)
    have hts' := mem_filter.mp (mem_coe.mp ht')
    apply hinj (mem_coe.mpr hts.1) (mem_coe.mpr hts'.1)
    simp only at h ⊢
    rw [hts.2, hts'.2, h]
  calc (T'.filter (fun t => t.1 = p)).card ≤ (univ : Finset S).card := by
        first
          | exact card_le_card_of_injOn (fun t => t.2.1) (fun t _ => mem_univ _) hinj'
          | exact card_le_card_of_injOn (fun t => t.2.1) (fun t _ => mem_coe.mpr (mem_univ _)) hinj'
    _ = S.card := by simp
end ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R2_H3
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R2.H3 := ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R2_H3.leaf