import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1.H1 := by
  intro L q f hq hf
  by_contra hcon
  push_neg at hcon
  have hsum : L.card = ∑ col ∈ Finset.range q, (L.filter (fun x => f x = col)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_range.2 (hf x hx))
  have h2 : ∑ col ∈ Finset.range q, q * (L.filter (fun x => f x = col)).card <
      ∑ col ∈ Finset.range q, L.card :=
    Finset.sum_lt_sum_of_nonempty (by simp; omega) (fun col hc => hcon col (Finset.mem_range.1 hc))
  rw [← Finset.mul_sum, ← hsum] at h2
  simp at h2
