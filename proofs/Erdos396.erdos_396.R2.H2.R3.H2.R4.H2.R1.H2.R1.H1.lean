import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R1.H2.R1
-- Credit: @futurum-dev

/-! Write n = i + p m with m = (n - i) / p. Then n mod p^(s+2) = i + p (m mod p^(s+1)) and
m mod p^(s+1) = m mod p^s + p^s d, where d is the s-th base-p digit of m. As p <= 2 d,
2 (n mod p^(s+2)) >= 2 p p^s d >= p^(s+2). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1.H1 := by
  intro n p i s hp hip hin hdvd hd
  obtain ⟨m, hm⟩ := hdvd
  have hn : n = i + p * m := by omega
  have hdivm : (n - i) / p = m := by rw [hm]; exact Nat.mul_div_cancel_left m hp
  rw [hdivm] at hd
  have h1 : n % p = i := by rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
  have h2 : n / p = m := by
    rw [hn, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hip, zero_add]
  have e : p ^ (s + 2) = p * p ^ (s + 1) := by ring
  rw [e, Nat.mod_mul, h1, h2, Nat.mod_pow_succ]
  have h3 : p * (p ^ s * p) ≤ p * (p ^ s * (2 * (m / p ^ s % p))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
  have e2 : p ^ (s + 1) = p ^ s * p := pow_succ p s
  rw [e2]
  nlinarith [Nat.zero_le i, Nat.zero_le (p * (m % p ^ s))]
