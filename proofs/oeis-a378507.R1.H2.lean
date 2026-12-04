import OMAReductions.R_oeis_a378507_R1

-- Step oeis-a378507.R1.H2: hypothesis H2 of reduction oeis-a378507.R1
-- Credit: @ehsanmok
-- Adapted from the merged proof of CarmichaelTotient.charmichaelTotient.R1.H2 (by JamesSlash and Pavel Pleskov).

open Nat in
theorem OMA.solution : OMA.R_oeis_a378507_R1.H2 := by
  have key (k : ℕ) (h6 : 6 ∣ k) (h7 : ¬ 7 ∣ k) : φ (6 * k) = φ (7 * k) := by
    have h := totient_gcd_mul_totient_mul 6 k
    norm_num [Nat.gcd_eq_left h6, show φ 6 = 2 from by decide] at h
    rw [totient_mul_of_prime_of_not_dvd (by decide : (7).Prime) h7]
    omega
  intro n h36 h49
  by_cases h7 : 7 ∣ n
  · obtain ⟨j, rfl⟩ := h7
    exact ⟨6 * j, by omega, by omega, key j (by omega) (by omega)⟩
  · obtain ⟨k, rfl⟩ : 6 ∣ n := by omega
    exact ⟨7 * k, by omega, by omega, (key k (by omega) (by omega)).symm⟩
