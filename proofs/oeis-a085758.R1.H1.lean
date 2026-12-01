import OMAReductions.R_oeis_a085758_R1

theorem OMA.solution : OMA.R_oeis_a085758_R1.H1 := by
  intro m x hx hφ h36 h49
  have eq : ∀ {w}, 6 ∣ w → ¬ 7 ∣ w → (6 * w).totient = (7 * w).totient := fun {w} h6 h7 => by
    rw [show 6 * w = 2 * (3 * w) by ring,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two (show 2 ∣ 3 * w by omega),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_three (show 3 ∣ w by omega),
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 7) h7]
    omega
  obtain ⟨t, rfl⟩ : 6 ∣ x := dvd_trans (by norm_num) h36
  by_cases h7 : 7 ∣ t
  · obtain ⟨u, rfl⟩ := h7
    refine ⟨6 * (6 * u), by omega, ?_, by omega⟩
    rw [← hφ, eq (dvd_mul_right 6 u) (fun ⟨v, hv⟩ => h49 ⟨v, by omega⟩),
      show 6 * (7 * u) = 7 * (6 * u) by ring]
  · exact ⟨7 * t, by omega, by rw [← hφ, ← eq (show 6 ∣ t by omega) h7], by omega⟩
