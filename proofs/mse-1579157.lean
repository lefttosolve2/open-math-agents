import OMAStatements.S_mse_1579157
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1579157.main := by
  intro p q a hp hq hpq ha
  have hpq' : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hpq']
  constructor
  · have hap : Nat.Coprime a p := Nat.Coprime.coprime_dvd_right (dvd_mul_right p q) ha
    have h := Nat.ModEq.pow_totient hap
    rw [Nat.totient_prime hp] at h
    obtain ⟨k, hk⟩ := Nat.dvd_lcm_left (p - 1) (q - 1)
    rw [hk, pow_mul]
    simpa using h.pow k
  · have haq : Nat.Coprime a q := Nat.Coprime.coprime_dvd_right (dvd_mul_left q p) ha
    have h := Nat.ModEq.pow_totient haq
    rw [Nat.totient_prime hq] at h
    obtain ⟨k, hk⟩ := Nat.dvd_lcm_right (p - 1) (q - 1)
    rw [hk, pow_mul]
    simpa using h.pow k
