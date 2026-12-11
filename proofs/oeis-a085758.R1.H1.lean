import OMAReductions.R_oeis_a085758_R1
import Mathlib

/-!
# Step H1 of oeis-a085758.R1

If `36 ∣ x` and `49 ∤ x`, then `x` is not the only solution of `φ(y) = φ(x)`: with `x = 6t` and
`7 ∤ t` the number `7t` works, and with `x = 42u`, `7 ∣ u`, the number `36u` works.
-/

namespace OMATotient36

/-- `φ(6t) = 6 φ(t)` when `6 ∣ t`. -/
theorem totient_six_mul {t : ℕ} (h2 : 2 ∣ t) (h3 : 3 ∣ t) : Nat.totient (6 * t) = 6 * Nat.totient t := by
  rw [show 6 * t = 2 * (3 * t) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_of_dvd_right h2 3),
    Nat.totient_mul_of_prime_of_dvd Nat.prime_three h3]
  ring

/-- `φ(7t) = 6 φ(t)` when `7 ∤ t`. -/
theorem totient_seven_mul {t : ℕ} (h7 : ¬ 7 ∣ t) : Nat.totient (7 * t) = 6 * Nat.totient t :=
  Nat.totient_mul_of_prime_of_not_dvd Nat.prime_seven h7

end OMATotient36

theorem OMA.solution : OMA.R_oeis_a085758_R1.H1 := by
  intro m x hx hφ h36 h49
  obtain ⟨t, rfl⟩ := (dvd_mul_right 6 6).trans h36
  have ht2 : 2 ∣ t := by omega
  have ht3 : 3 ∣ t := by omega
  by_cases h7 : 7 ∣ t
  · obtain ⟨u, rfl⟩ := h7
    have hu7 : ¬ 7 ∣ 6 * u := by rintro ⟨v, hv⟩; exact h49 ⟨v, by omega⟩
    refine ⟨6 * (6 * u), by omega, ?_, by omega⟩
    rw [← hφ, OMATotient36.totient_six_mul (by omega) (by omega),
      show 6 * (7 * u) = 7 * (6 * u) by ring, OMATotient36.totient_seven_mul hu7]
  · refine ⟨7 * t, by omega, ?_, by omega⟩
    rw [← hφ, OMATotient36.totient_seven_mul h7, OMATotient36.totient_six_mul ht2 ht3]
