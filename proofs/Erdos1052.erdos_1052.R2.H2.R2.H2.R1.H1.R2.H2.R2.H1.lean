import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R2.H1 := by
  intro c a S hc ha _hS heq
  have hc0 : c ≠ 0 := by
    intro h
    rw [h] at hc
    obtain ⟨k, hk⟩ := hc
    omega
  set b := 2 ^ a * c
  have hb0 : b ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hc0
  have hfac : b.factorization 2 = a := by
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hc0, Finsupp.add_apply]
    have hpow : (2 ^ a).factorization 2 = a := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul,
        Nat.prime_two.factorization_self, Nat.mul_one]
    have hodd : c.factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      obtain ⟨k, hk⟩ := hc
      have : (2 * k + 1) % 2 = 0 := by simpa [hk] using Nat.mod_eq_zero_of_dvd hd
      omega
    simp [hpow, hodd]
  have hmem : 2 ∈ b.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hb0⟩
    refine ⟨2 ^ (a - 1) * c, ?_⟩
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
      calc
        2 ^ a = 2 ^ (a - 1 + 1) := by congr 1; omega
        _ = 2 ^ (a - 1) * 2 := by rw [Nat.pow_succ]
        _ = 2 * 2 ^ (a - 1) := by rw [Nat.mul_comm]
    rw [hpow, Nat.mul_assoc]
  have hu : 1 + 2 ^ a ∣ ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p) := by
    have hterm : (1 + 2 ^ b.factorization 2) = 1 + 2 ^ a := by rw [hfac]
    rw [← hterm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ b.factorization p) hmem
  have hleft : 1 + 2 ^ a ∣ 2 * b * ∏ p ∈ S, p := by
    have hmul := dvd_mul_of_dvd_left hu (∏ p ∈ S, (1 + p))
    simpa [heq] using hmul
  have hrhs : 2 * b * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    calc
      2 * b * ∏ p ∈ S, p = 2 * (2 ^ a * c) * ∏ p ∈ S, p := by rfl
      _ = (2 * 2 ^ a) * c * ∏ p ∈ S, p := by rw [Nat.mul_assoc]
      _ = (2 ^ a * 2) * c * ∏ p ∈ S, p := by rw [Nat.mul_comm 2 (2 ^ a)]
      _ = 2 ^ (a + 1) * c * ∏ p ∈ S, p := by rw [← Nat.pow_succ]
      _ = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by rw [Nat.mul_assoc]
  have hcop : Nat.Coprime (1 + 2 ^ a) (2 ^ (a + 1)) := by
    rw [Nat.coprime_pow_right_iff (by omega : 0 < a + 1), Nat.coprime_iff_gcd_eq_one]
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
      calc
        2 ^ a = 2 ^ (a - 1 + 1) := by congr 1; omega
        _ = 2 ^ (a - 1) * 2 := by rw [Nat.pow_succ]
        _ = 2 * 2 ^ (a - 1) := by rw [Nat.mul_comm]
    rw [hpow, Nat.gcd_add_mul_left_left, Nat.gcd_one_left]
  rw [hrhs] at hleft
  exact (hcop.dvd_mul_left).mp hleft
