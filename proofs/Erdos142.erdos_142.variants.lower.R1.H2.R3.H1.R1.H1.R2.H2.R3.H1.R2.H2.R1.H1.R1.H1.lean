import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R1
import Mathlib

/-!
# Averaging over the p^4 shift quadruples

Step H1 of reduction R1.H2.R3.H1.R1.H1.R2.H2.R3.H1.R2.H2.R1.H1.R1 of Erdős 142 (reduction by
@drdedge): for G : ZMod p → (Fin 4 → ZMod p) → ℝ with Σ_x Σ_h G x h ≥ B p^5 there is a quadruple h
with Σ_x G x h ≥ B p. Elementary averaging.

Proof. exchange the sums; there are p^4 quadruples h, so if every inner sum were below B p the
total would be below B p^5.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R1.H1 := by
  intro p _ G B h
  by_contra hcon
  push Not at hcon
  rw [Finset.sum_comm] at h
  have hlt : ∑ h : Fin (5 - 1) → ZMod p, ∑ x : ZMod p, G x h
      < ∑ _h : Fin (5 - 1) → ZMod p, B * (p : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun h _ => hcon h)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul] at hlt
  have e : (((p ^ (5 - 1) : ℕ)) : ℝ) * (B * (p : ℝ)) = B * (p : ℝ) ^ 5 := by
    rw [show (5 - 1 : ℕ) = 4 from rfl]
    push_cast
    ring
  rw [e] at hlt
  linarith
