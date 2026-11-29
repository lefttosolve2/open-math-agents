import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
# Averaging over the p^(k-1) shift tuples

Step H1 of reduction R1.H2.R3.H1.R1.H1.R2.H2.R3.H1.R2.H2.R1.H2.R1 of Erdős 142 (reduction by
@drdedge): for k ≥ 1 and G : ZMod p → (Fin (k - 1) → ZMod p) → ℝ with Σ_x Σ_h G x h ≥ B p^k there
is a tuple h with Σ_x G x h ≥ B p. Elementary averaging.

Proof. exchange the sums; there are p^(k-1) tuples h, so if every inner sum were below B p the
total would be below B p^k.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R1.H1 := by
  intro k p _ G B hk h
  by_contra hcon
  push Not at hcon
  rw [Finset.sum_comm] at h
  have hlt : ∑ h : Fin (k - 1) → ZMod p, ∑ x : ZMod p, G x h
      < ∑ _h : Fin (k - 1) → ZMod p, B * (p : ℝ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun h _ => hcon h)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul] at hlt
  have e : (((p ^ (k - 1) : ℕ)) : ℝ) * (B * (p : ℝ)) = B * (p : ℝ) ^ k := by
    have hk' : k = (k - 1) + 1 := by omega
    rw [Nat.cast_pow]
    conv_rhs => rw [hk', pow_succ]
    ring
  rw [e] at hlt
  linarith
