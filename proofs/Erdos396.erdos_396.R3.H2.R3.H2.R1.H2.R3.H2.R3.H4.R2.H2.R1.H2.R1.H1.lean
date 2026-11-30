import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3_H4_R2_H2_R1_H2_R1
import Mathlib

open Finset
open scoped BigOperators Nat

private lemma two_mul_div_eq (X q : ℕ) (hq : 0 < q) :
    (2 * X) / q = 2 * (X / q) + if q ≤ 2 * (X % q) then 1 else 0 := by
  have hmod : X % q < q := Nat.mod_lt X hq
  have hdiv : q * (X / q) + X % q = X := Nat.div_add_mod X q
  split_ifs with h
  · set r : ℕ := 2 * (X % q) - q
    have hr : 2 * (X % q) = q + r := by omega
    have h2 : 2 * X = q * (2 * (X / q) + 1) + r := by
      calc 2 * X = 2 * (q * (X / q) + X % q) := by rw [hdiv]
        _ = 2 * (q * (X / q)) + 2 * (X % q) := by ring
        _ = 2 * (q * (X / q)) + (q + r) := by rw [hr]
        _ = q * (2 * (X / q) + 1) + r := by ring
    have hrem : r / q = 0 := Nat.div_eq_of_lt (by omega)
    rw [h2, Nat.mul_add_div hq, hrem, add_zero]
  · have h2 : 2 * X = q * (2 * (X / q)) + 2 * (X % q) := by
      calc 2 * X = 2 * (q * (X / q) + X % q) := by rw [hdiv]
        _ = q * (2 * (X / q)) + 2 * (X % q) := by ring
    have hrem : (2 * (X % q)) / q = 0 := Nat.div_eq_of_lt (by omega)
    rw [h2, Nat.mul_add_div hq, hrem, add_zero]

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R3_H4_R2_H2_R1_H2_R1.H1 := by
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
  have hsum : ∑ j ∈ Icc 1 L, (2 * X) / p ^ j =
      2 * (∑ j ∈ Icc 1 L, X / p ^ j) +
      ((Icc 1 L).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
    have hterm : ∀ j ∈ Icc 1 L,
        (2 * X) / p ^ j = 2 * (X / p ^ j) + if p ^ j ≤ 2 * (X % p ^ j) then 1 else 0 :=
      fun j _ => two_mul_div_eq X (p ^ j) (pow_pos hp.pos j)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.card_filter]
  omega
