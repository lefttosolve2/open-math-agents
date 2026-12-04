import OMAStatements.S_mse_4801233
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4801233.main := by
  intro p q hp hq ⟨n, hn⟩
  have h1 : p ∣ n * n := ⟨p + q, by rw [← hn]; ring⟩
  have h2 : p ∣ n := ((Nat.Prime.dvd_mul hp).mp h1).elim id id
  obtain ⟨m, rfl⟩ := h2
  have h3 : p + q = p * (m * m) := by
    have : p * (p + q) = p * (p * (m * m)) := by
      calc p * (p + q) = p ^ 2 + p * q := by ring
        _ = p * m * (p * m) := hn
        _ = p * (p * (m * m)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have h4 : p ∣ q := (Nat.dvd_add_right (dvd_refl p)).mp ⟨m * m, h3⟩
  have h5 : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp h4
  rw [← h5] at h3
  have h6 : 2 = m * m := by
    have : p * 2 = p * (m * m) := by rw [← h3]; ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  rcases (by omega : m ≤ 1 ∨ 2 ≤ m) with h | h
  · interval_cases m <;> omega
  · nlinarith
