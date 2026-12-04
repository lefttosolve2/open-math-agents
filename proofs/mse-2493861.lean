import OMAStatements.S_mse_2493861
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2493861.main := by
  intro a b c ha1 ha9 hb hc h hp
  have e : (20 * a + b) ^ 2 = 4 * a * (100 * a + 10 * b + c) + 9 := by
    ring_nf
    ring_nf at h
    linarith
  obtain ⟨u, hu⟩ : ∃ u, 20 * a + b = u + 3 := ⟨20 * a + b - 3, by omega⟩
  rw [hu] at e
  have e2 : u * (u + 6) = 4 * a * (100 * a + 10 * b + c) := by nlinarith [e]
  have hd : (100 * a + 10 * b + c) ∣ u * (u + 6) := ⟨4 * a, by rw [e2]; ring⟩
  rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h1
  · have := Nat.le_of_dvd (by omega) h1
    omega
  · have := Nat.le_of_dvd (by omega) h1
    omega
