import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2

open EuclideanGeometry 
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2.H1
  intro n S hS T' hinj
  have hinj' : Set.InjOn (fun t : S × S × S => (t.1, t.2.1)) ↑T' := by
    intro t ht t' ht' h
    simp only [Prod.mk.injEq] at h
    apply hinj ht ht'
    simp only
    rw [h.1, h.2]
  have h1 : T'.card ≤ S.card * S.card := by
    calc T'.card ≤ (Finset.univ : Finset (S × S)).card := by
          first
            | exact Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1)) (fun t _ => Finset.mem_univ _) hinj'
            | exact Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1)) (fun t _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj'
      _ = S.card * S.card := by simp
  refine ⟨h1, h1.trans ?_⟩
  rw [sq]; exact Nat.mul_le_mul hS hS
