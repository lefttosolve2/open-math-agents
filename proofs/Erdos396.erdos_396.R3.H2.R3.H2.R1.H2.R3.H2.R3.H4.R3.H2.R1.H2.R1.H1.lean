import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3_H4_R3_H2_R1_H2_R1
import Mathlib

open Finset
open scoped BigOperators Nat

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3_H4_R3_H2_R1_H2_R1.H1 := by
  intro p X hp
  by_cases hX : X = 0
  · subst hX
    simp [Nat.centralBinom]
  have : Fact p.Prime := ⟨hp⟩
  have hcb_mul : Nat.centralBinom X * (X ! * X !) = (2 * X) ! := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (show X ≤ 2 * X by omega)
    have hsub : 2 * X - X = X := by omega
    rw [hsub] at h
    linarith
  have hfact_eq : (Nat.centralBinom X).factorization p + 2 * (X !).factorization p =
      ((2 * X) !).factorization p := by
    have hpos1 : Nat.centralBinom X ≠ 0 := (Nat.centralBinom_pos X).ne'
    have hpos2 : X ! ≠ 0 := Nat.factorial_ne_zero X
    have h1 := congrArg (fun n => n.factorization p) hcb_mul
    rw [Nat.factorization_mul hpos1 (mul_ne_zero hpos2 hpos2),
      Nat.factorization_mul hpos2 hpos2, Finsupp.add_apply, Finsupp.add_apply] at h1
    omega
  set L := Nat.log p (2 * X)
  have hlt2X : Nat.log p (2 * X) < L + 1 := Nat.lt_succ_self L
  have hltX : Nat.log p X < L + 1 := Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  have hIco : Ico 1 (L + 1) = Icc 1 L := by
    ext j
    simp only [mem_Ico, mem_Icc]
    omega
  have hv2X : ((2 * X) !).factorization p = ∑ j ∈ Icc 1 L, (2 * X) / p ^ j := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hlt2X, hIco]
  have hvX : (X !).factorization p = ∑ j ∈ Icc 1 L, X / p ^ j := by
    rw [Nat.factorization_def _ hp, padicValNat_factorial hltX, hIco]
  have hterm : ∀ j ∈ Icc 1 L,
      ((2 * X) / p ^ j - 2 * (X / p ^ j)) + 2 * (X / p ^ j) = (2 * X) / p ^ j := by
    intro j _
    have hq : 0 < p ^ j := pow_pos hp.pos j
    have hle : 2 * (X / p ^ j) ≤ (2 * X) / p ^ j := by
      rw [Nat.le_div_iff_mul_le hq]
      have hdiv := Nat.div_mul_le_self X (p ^ j)
      linarith
    exact Nat.sub_add_cancel hle
  have hsum : (∑ j ∈ Icc 1 L, ((2 * X) / p ^ j - 2 * (X / p ^ j))) +
      2 * (∑ j ∈ Icc 1 L, X / p ^ j) = ∑ j ∈ Icc 1 L, (2 * X) / p ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm
  omega
