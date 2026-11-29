import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3_H2

open EuclideanGeometry
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3.H2
  intro U V W z₀ hz₀ Q
  rw [sq, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
  · intro q hq
    obtain ⟨hqQ, h1, h2, h3, h4, h5, h6⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hprod, -⟩ := Finset.mem_filter.mp hqQ
    obtain ⟨hU, hV⟩ := Finset.mem_product.mp hprod
    obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hU
    obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hV
    apply Finset.mem_coe.mpr
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu1, hv1⟩, h1, h2, h5⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu2, hv2⟩, h3, h4, h6⟩⟩
  · intro q _ q' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨a, b⟩, c, d⟩ := h
    exact Prod.ext (Prod.ext a c) (Prod.ext b d)

end ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3_H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3.H2 := ODStep_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3_H2.leaf
