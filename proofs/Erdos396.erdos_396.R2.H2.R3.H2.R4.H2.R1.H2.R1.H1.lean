import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R1.H1 := by
  intro n p i s hp hip hin hdiv hle
  have hmod : n % p = i := by
    have h0 : (n - i) % p = 0 := Nat.mod_eq_zero_of_dvd hdiv
    calc
      n % p = ((n - i) + i) % p := by rw [Nat.sub_add_cancel hin]
      _ = ((n - i) % p + i % p) % p := Nat.add_mod _ _ _
      _ = (0 + i % p) % p := by rw [h0]
      _ = i % p := by simp
      _ = i := Nat.mod_eq_of_lt hip
  have hsub : n - i = p * (n / p) := by
    have h := (Nat.mod_add_div n p).symm
    rw [hmod, Nat.add_comm] at h
    exact h
  have hquot : (n - i) / p = n / p := by
    rw [hsub, Nat.mul_div_cancel_left _ hp]
  have hdivp : (n / p) / p ^ s = n / p ^ (s + 1) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
  have hle' : p ≤ 2 * ((n / p ^ (s + 1)) % p) := by
    simpa [hquot, hdivp] using hle
  calc
    p ^ (s + 2) = p ^ (s + 1) * p := by rw [Nat.pow_succ]
    _ = p * p ^ (s + 1) := by rw [Nat.mul_comm]
    _ ≤ (2 * ((n / p ^ (s + 1)) % p)) * p ^ (s + 1) := Nat.mul_le_mul_right _ hle'
    _ = 2 * (((n / p ^ (s + 1)) % p) * p ^ (s + 1)) := by rw [Nat.mul_assoc]
    _ = 2 * (p ^ (s + 1) * ((n / p ^ (s + 1)) % p)) := by
        rw [Nat.mul_comm ((n / p ^ (s + 1)) % p)]
    _ ≤ 2 * (n % p ^ (s + 1) + p ^ (s + 1) * ((n / p ^ (s + 1)) % p)) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ = 2 * (n % p ^ (s + 2)) := by rw [← Nat.mod_pow_succ]
