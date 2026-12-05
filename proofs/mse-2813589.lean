import OMAStatements.S_mse_2813589
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2813589.main := by
  intro a b c d ha hb hc hd h hp
  have key : (a + b + c + d) * a = (a + b) * (a + c) := by
    have e : (a + b + c + d) * a = a * a + a * b + a * c + a * d := by ring
    rw [e, h]
    ring
  have hdvd : (a + b + c + d) ∣ (a + b) * (a + c) := ⟨a, key.symm⟩
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h1 | h1
  · have := Nat.le_of_dvd (by omega) h1
    omega
  · have := Nat.le_of_dvd (by omega) h1
    omega
