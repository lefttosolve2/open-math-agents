import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1
import Mathlib
namespace OMAProof96506H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1.H1 := by
  intro α β _ _ T' f
  let I := T'.image f
  let F : β → Finset α := fun b => T'.filter (fun y => f y = b)
  have hsum : T'.card = ∑ b ∈ I, (F b).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem f hx)
  have hp1 : ((T' ×ˢ T').filter (fun p => f p.1 = f p.2)).card =
      (T'.offDiag.filter (fun p => f p.1 = f p.2)).card + T'.card := by
    rw [← Finset.diag_union_offDiag, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.disjoint_diag_offDiag T'))]
    have hd : T'.diag.filter (fun p => f p.1 = f p.2) = T'.diag :=
      Finset.filter_true_of_mem (fun p hp => by rw [Finset.mem_diag] at hp; rw [hp.2])
    rw [hd, Finset.diag_card, add_comm]
  have hp2 : ((T' ×ˢ T').filter (fun p => f p.1 = f p.2)).card =
      ∑ x ∈ T', (T'.filter (fun y => f x = f y)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl (fun x _ => (Finset.card_filter _ _).symm)
  have hp3 : ∑ x ∈ T', (T'.filter (fun y => f x = f y)).card = ∑ b ∈ I, (F b).card ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := I) (fun x hx => Finset.mem_image_of_mem f hx)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_congr rfl (g := fun _ => (F b).card), Finset.sum_const, smul_eq_mul, sq]
    intro x hx
    rw [Finset.mem_filter] at hx
    show (T'.filter (fun y => f x = f y)).card = (T'.filter (fun y => f y = b)).card
    rw [hx.2]
    congr 1
    ext y
    simp only [Finset.mem_filter, eq_comm]
  have hsq : (T'.offDiag.filter (fun p => f p.1 = f p.2)).card + T'.card = ∑ b ∈ I, (F b).card ^ 2 := by
    rw [← hp1, hp2, hp3]
  have hsqR : ((T'.offDiag.filter (fun p => f p.1 = f p.2)).card : ℝ) + (T'.card : ℝ) =
      ∑ b ∈ I, ((F b).card : ℝ) ^ 2 := by exact_mod_cast hsq
  calc (T'.card : ℝ) ^ 2 = (∑ b ∈ I, ((F b).card : ℝ)) ^ 2 := by rw [hsum]; push_cast; rfl
    _ ≤ (I.card : ℝ) * ∑ b ∈ I, ((F b).card : ℝ) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = _ := by rw [hsqR]

end OMAProof96506H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1.H1 := OMAProof96506H1.main
