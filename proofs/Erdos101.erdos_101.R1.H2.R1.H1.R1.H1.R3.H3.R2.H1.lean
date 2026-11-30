import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2
import Mathlib
namespace OMAProof83206H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2.H1 := by
  intro n S hn T' hinj
  have hle : T'.card ≤ S.card * S.card := by
    have h := Finset.card_le_card_of_injOn (fun t : S × S × S => (t.1, t.2.1))
      (s := T') (t := (Finset.univ : Finset (S × S))) (fun _ _ => Finset.mem_univ _) ?_
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe] at h
      exact h
    · intro t ht u hu he
      simp only [Prod.mk.injEq] at he
      apply hinj ht hu
      simp only [he.1, he.2]
  refine ⟨hle, le_trans hle ?_⟩
  rw [sq]
  exact Nat.mul_le_mul hn hn

end OMAProof83206H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2.H1 := OMAProof83206H1.main
