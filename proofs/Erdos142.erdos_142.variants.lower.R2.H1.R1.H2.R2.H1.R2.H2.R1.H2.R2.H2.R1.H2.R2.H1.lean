import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1_H2_R2
import Mathlib

/-!
# If fewer than half the points are poor, more than half are rich

Step H1 of reduction R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2.H2.R1.H2.R2 of Erdős 142 (reduction by
@drdedge): call x in A poor if |A| · #{s ≤ N : x + s, x + 2s in A} ≤ N and rich otherwise; if
fewer than half of the points of A are poor then more than half are rich. Elementary.

Proof. the poor and the rich points partition A, so their numbers add up to |A|.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1_H2_R2.H1 := by
  intro N A h
  have hsplit := Finset.card_filter_add_card_filter_not (s := A)
    (fun x => A.card * ((Finset.Icc 1 N).filter (fun s => x + s ∈ A ∧ x + 2 * s ∈ A)).card ≤ N)
  have heq : A.filter (fun x => ¬ (A.card *
        ((Finset.Icc 1 N).filter (fun s => x + s ∈ A ∧ x + 2 * s ∈ A)).card ≤ N))
      = A.filter (fun x => N < A.card *
        ((Finset.Icc 1 N).filter (fun s => x + s ∈ A ∧ x + 2 * s ∈ A)).card) :=
    Finset.filter_congr (fun x _ => not_le)
  rw [heq] at hsplit
  omega
