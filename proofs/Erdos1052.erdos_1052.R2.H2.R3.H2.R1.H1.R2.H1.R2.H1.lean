import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H1_R2
import Mathlib

/-! The odd factor `2 ^ a + 1` of the unitary product divides `c * ∏ p`. -/

open Finset Nat

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H1_R2.H1 := by
  intro c a S hc ha hS hEq
  set b : ℕ := 2 ^ a * c
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hb0 : b ≠ 0 := mul_ne_zero (pow_ne_zero a (by decide)) hc0
  have : Fact (2 : ℕ).Prime := ⟨prime_two⟩
  have hbdef : b = 2 ^ a * c := rfl
  have h2fac : (2 : ℕ).factorization 2 = 1 := by
    rw [factorization_def _ prime_two, padicValNat_self]
  have hpow : ∀ k, (2 ^ k).factorization 2 = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, Nat.factorization_mul (pow_ne_zero _ (by decide)) (by decide)]
      simp [Finsupp.add_apply, ih, h2fac]
  have hfac : b.factorization 2 = a := by
    rw [factorization_def b prime_two, hbdef]
    rw [padicValNat.mul (pow_ne_zero a (by decide)) hc0]
    have hodd : padicValNat 2 c = 0 :=
      padicValNat.eq_zero_of_not_dvd (Odd.not_two_dvd_nat hc)
    rw [← factorization_def _ prime_two, hpow, hodd]
    omega
  have h2mem : 2 ∈ b.primeFactors := by
    rw [mem_primeFactors]
    exact ⟨prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c, hb0⟩
  have hsplit :
      (∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)) =
        (2 ^ a + 1) *
          ∏ p ∈ b.primeFactors.erase 2, (1 + p ^ b.factorization p) := by
    have hmul :=
      mul_prod_erase b.primeFactors (fun p => 1 + p ^ b.factorization p) h2mem
    have hterm : 1 + 2 ^ b.factorization 2 = 2 ^ a + 1 := by
      rw [hfac, add_comm]
    simpa [hterm, mul_comm] using hmul.symm
  have hb2 : 2 * b = 2 ^ (a + 1) * c := by
    rw [hbdef]
    calc
      2 * (2 ^ a * c) = (2 * 2 ^ a) * c := by rw [← mul_assoc]
      _ = (2 ^ 1 * 2 ^ a) * c := by rw [pow_one]
      _ = 2 ^ (1 + a) * c := by rw [← pow_add]
      _ = 2 ^ (a + 1) * c := by rw [add_comm]
  have hdvd : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have hassoc : 2 ^ (a + 1) * (c * ∏ p ∈ S, p) = 2 * b * ∏ p ∈ S, p := by
      calc
        2 ^ (a + 1) * (c * ∏ p ∈ S, p) = (2 ^ (a + 1) * c) * ∏ p ∈ S, p := by rw [mul_assoc]
        _ = (2 * b) * ∏ p ∈ S, p := by rw [← hb2]
        _ = 2 * b * ∏ p ∈ S, p := by rw [mul_assoc]
    rw [hassoc, ← hEq, hsplit]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hnot : ¬ 2 ∣ 2 ^ a + 1 := by
    intro h
    have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have h' : 2 ∣ 1 + 2 ^ a := by rwa [add_comm] at h
    have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2a).mp h'
    omega
  have hodd : Odd (2 ^ a + 1) := by
    refine ⟨2 ^ (a - 1), ?_⟩
    have ha1 : a = a - 1 + 1 := by omega
    rw [ha1, Nat.pow_succ, mul_comm]
    have hexp : a - 1 + 1 - 1 = a - 1 := by omega
    rw [hexp]
  have hcop : Coprime (2 ^ a + 1) (2 ^ (a + 1)) :=
    (coprime_two_right.mpr hodd).pow_right _
  exact hcop.dvd_of_dvd_mul_left hdvd
