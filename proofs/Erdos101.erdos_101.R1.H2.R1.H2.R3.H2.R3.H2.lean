import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R3
-- uses note #253674

open Finset EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3.H2 := by
  intro U V W z _
  dsimp only
  rw [pow_two, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
  · intro q hq
    obtain ⟨hQ, hz1, hz2, hz3, hz4, hl1, hl2⟩ := Finset.mem_filter.mp hq
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hQ).1
    obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hu
    obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu1, hv1⟩, hz1, hz2, hl1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu2, hv2⟩, hz3, hz4, hl2⟩⟩
  · intro q _ r _ heq
    exact Prod.ext (Prod.ext (congrArg (fun x => x.1.1) heq) (congrArg (fun x => x.2.1) heq))
      (Prod.ext (congrArg (fun x => x.1.2) heq) (congrArg (fun x => x.2.2) heq))
