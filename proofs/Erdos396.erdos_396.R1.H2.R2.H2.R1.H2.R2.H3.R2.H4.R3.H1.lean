import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H4_R3
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2.H4.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2.H4.R3
-- Credit: @samshapley
-- (k+1)! * C(n, k+1) = n (n-1) ... (n-k). Since p^(k+1) divides n+1, the factor n-i is
-- congruent to -(i+1) modulo p^(k+1), and i+1 < p^(k+1), so n-i and i+1 have the same
-- exponent of p. Hence the product has the same exponent of p as (k+1)!, which is at most k+1.

lemma OMA.aux (p K a b : ℕ) (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) (hbK : b ≤ K)
    (h : p ^ K ∣ a + b) : a.factorization p = b.factorization p := by
  have he : b.factorization p < K := by
    have h1 : p ^ b.factorization p ∣ b := Nat.ordProj_dvd b p
    have h2 : p ^ b.factorization p ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) h1
    have h3 : K < p ^ K := Nat.lt_pow_self hp.one_lt
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by omega)
  apply le_antisymm
  · by_contra hc
    push_neg at hc
    have h1 : p ^ (b.factorization p + 1) ∣ a := (hp.pow_dvd_iff_le_factorization ha).mpr hc
    have h2 : p ^ (b.factorization p + 1) ∣ a + b := (pow_dvd_pow p (by omega)).trans h
    have h3 : p ^ (b.factorization p + 1) ∣ b := (Nat.dvd_add_right h1).mp h2
    have h4 := (hp.pow_dvd_iff_le_factorization hb).mp h3
    omega
  · have h1 : p ^ b.factorization p ∣ b := Nat.ordProj_dvd b p
    have h2 : p ^ b.factorization p ∣ a + b := (pow_dvd_pow p (by omega)).trans h
    have h3 : p ^ b.factorization p ∣ a := (Nat.dvd_add_left h1).mp h2
    exact (hp.pow_dvd_iff_le_factorization ha).mp h3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2_H4_R3.H1 := by
  intro k n p hp hkn _ hdvd
  have hfc : (k + 1).factorial * n.choose (k + 1) = n.descFactorial (k + 1) :=
    (Nat.descFactorial_eq_factorial_mul_choose n (k + 1)).symm
  have hch : n.choose (k + 1) ≠ 0 := (Nat.choose_pos hkn).ne'
  have hfa : (k + 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hsum : (k + 1).factorial.factorization p + (n.choose (k + 1)).factorization p
      = (n.descFactorial (k + 1)).factorization p := by
    rw [← hfc, Nat.factorization_mul hfa hch]
    rfl
  have e1 : (n.descFactorial (k + 1)).factorization p
      = ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
    rw [Nat.descFactorial_eq_prod_range,
      Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega)]
    simp
  have e2 : (k + 1).factorial.factorization p
      = ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p := by
    rw [← Finset.prod_range_add_one_eq_factorial,
      Nat.factorization_prod (fun i _ => by omega)]
    simp
  have hd : (n.descFactorial (k + 1)).factorization p = (k + 1).factorial.factorization p := by
    rw [e1, e2]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact OMA.aux p (k + 1) (n - i) (i + 1) hp (by omega) (by omega) (by omega)
      (by rw [show n - i + (i + 1) = n + 1 by omega]; exact hdvd)
  rw [hsum, hd]
  exact (Nat.factorization_factorial_le_div_pred hp (k + 1)).trans (Nat.div_le_self _ _)
