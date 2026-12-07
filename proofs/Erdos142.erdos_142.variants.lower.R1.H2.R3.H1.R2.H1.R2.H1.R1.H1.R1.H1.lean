import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R1
open Finset

/-!
# Pigeonhole for a colouring of ZMod p

prime p and g : ZMod p → ℕ with all values below q, some r < q has p ≤ q · |{u : g u = r}|.
Elementary.

Proof. the fibres of g over r < q partition ZMod p, so their sizes add up to p; if q times each
fibre were below p, summing over the q values of r would give q p < q p.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R1.H1 := by
  intro p q _ g hg
  by_contra hcon
  push_neg at hcon
  have hcard : (univ : Finset (ZMod p)).card
      = ∑ r ∈ range q, (univ.filter (fun u : ZMod p => g u = r)).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_range.2 (hg x))
  have hp : (univ : Finset (ZMod p)).card = p := by simp
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (hg 0)
  have hlt : ∑ r ∈ range q, q * (univ.filter (fun u : ZMod p => g u = r)).card
      < ∑ r ∈ range q, p :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 hq.ne')
      (fun r hr => hcon r (mem_range.1 hr))
  rw [← mul_sum, ← hcard, hp, sum_const, card_range, smul_eq_mul] at hlt
  omega
