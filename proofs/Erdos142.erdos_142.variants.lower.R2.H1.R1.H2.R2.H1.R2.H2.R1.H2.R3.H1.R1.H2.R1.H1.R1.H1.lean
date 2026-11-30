import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# A point starting at least eleven 3-term progressions with step divisible by 144

Step H1 of reduction R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R3.H1.R1.H2.R1.H1.R1
of Erdős 142 (reduction by @drdedge): if A ⊆ [1, N] has more than 10 N pairs (a, d), 1 ≤ d ≤ N, 144 | d, with a, a + d, a +
2d in A, then some a in A has at least eleven such d. Elementary pigeonhole.

Proof. the number of pairs is the sum over a in A of the number of admissible d; if every a had at
most ten, the total would be at most 10 |A| ≤ 10 N.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1_H2_R1_H1_R1.H1 := by
  intro N A hA h
  by_contra hcon
  push Not at hcon
  have hT : ((A ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 144 ∣ p.2)).card
      = ∑ a ∈ A, ((Finset.Icc 1 N).filter
          (fun d => a + d ∈ A ∧ a + 2 * d ∈ A ∧ 144 ∣ d)).card := by
    simp only [Finset.card_filter, Finset.sum_product]
  have hle : ∑ a ∈ A, ((Finset.Icc 1 N).filter
        (fun d => a + d ∈ A ∧ a + 2 * d ∈ A ∧ 144 ∣ d)).card
      ≤ ∑ _a ∈ A, 10 := Finset.sum_le_sum (fun a ha => Nat.lt_succ_iff.mp (hcon a ha))
  rw [Finset.sum_const, smul_eq_mul] at hle
  have hc : A.card ≤ N := by
    have h1 := Finset.card_le_card hA
    simpa using h1
  omega
