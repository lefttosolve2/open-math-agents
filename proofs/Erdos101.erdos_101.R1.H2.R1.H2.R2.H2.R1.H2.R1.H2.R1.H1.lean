import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1
-- Credit: @josusanmartin
-- Each line in B is determined by a chosen pair of points, one in X and one in Y.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro X Y B h
  choose! fx hx fy hy hL using h
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun L => (fx L, fy L))
  · intro L hLB
    exact Finset.mem_product.mpr ⟨hx L hLB, hy L hLB⟩
  · intro L hLB L' hLB' heq
    have hh : (fx L, fy L) = (fx L', fy L') := heq
    have e1 : fx L = fx L' := (Prod.mk.inj hh).1
    have e2 : fy L = fy L' := (Prod.mk.inj hh).2
    refine (hL L hLB).trans ?_
    rw [e1, e2]
    exact (hL L' hLB').symm
