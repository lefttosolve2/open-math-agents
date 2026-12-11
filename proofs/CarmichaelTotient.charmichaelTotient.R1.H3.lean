import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1

open Nat in
theorem OMA.solution : OMA.R_CarmichaelTotient_charmichaelTotient_R1.H3 := by
  intro x a b hn
  have swap {m : ℕ} (a : 42 ∣ m) (b : ¬ 43 ∣ m) : φ (42*m) = φ (43*m) := by
    have e := totient_gcd_mul_totient_mul 42 m
    rw [gcd_eq_left a, show φ 42 = 12 by decide] at e
    rw [totient_mul_of_prime_of_not_dvd (by decide) b]
    omega
  by_cases h : 43 ∣ x
  · obtain ⟨m, rfl⟩ := h
    refine ⟨42*m, ?_, swap ?_ ?_⟩ <;> omega
  · obtain ⟨m, rfl⟩ : 42 ∣ x := by omega
    refine ⟨43*m, ?_, (swap ?_ ?_).symm⟩ <;> omega
