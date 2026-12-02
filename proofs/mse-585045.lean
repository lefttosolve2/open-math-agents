import OMAStatements.S_mse_585045
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_585045.main := by
  intro a p ha hp h hd
  have e1 : Nat.totient (a * p) = p * Nat.totient a := by
    rw [mul_comm]
    exact Nat.totient_mul_of_prime_of_dvd hp hd
  rw [e1, Nat.totient_prime hp] at h
  have hpos : 0 < Nat.totient a := Nat.totient_pos.mpr ha
  have h2 := hp.two_le
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  nlinarith
