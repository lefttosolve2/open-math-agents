import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1

open Nat in
theorem OMA.solution : OMA.R_CarmichaelTotient_charmichaelTotient_R1.H2 := by
  intro x a hn
  have swap {m : ℕ} (a : 6 ∣ m) (b : ¬ 7 ∣ m) : φ (6*m) = φ (7*m) := by
    have e := totient_gcd_mul_totient_mul 6 m
    rw [gcd_eq_left a, show φ 6 = 2 by decide] at e
    rw [totient_mul_of_prime_of_not_dvd (by decide) b]
    omega
  by_cases h : 7 ∣ x
  · obtain ⟨m, rfl⟩ := h
    refine ⟨6*m, ?_, swap ?_ ?_⟩ <;> omega
  · obtain ⟨m, rfl⟩ : 6 ∣ x := by omega
    refine ⟨7*m, ?_, (swap ?_ ?_).symm⟩ <;> omega
