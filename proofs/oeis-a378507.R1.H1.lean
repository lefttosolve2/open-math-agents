import OMAReductions.R_oeis_a378507_R1
import Mathlib

-- Step oeis-a378507.R1.H1: hypothesis H1 of reduction oeis-a378507.R1
-- Credit: @gitprivclaude
-- Adapted from proofs/CarmichaelTotient.charmichaelTotient.R1.H1.lean (that file names no author).
-- Exchange of the primes 2 and 3: odd x pairs with 2x, x = 2m with m odd with m,
-- and 4 ∣ x with 3x/2 if 3 ∤ x, with 2x/3 if 3 ∣ x (then 9 ∤ x).

namespace CarmichaelClassicalSteps

open Nat

theorem partner_of_not_dvd_36 :
    ∀ x : ℕ, 1 ≤ x → ¬ 36 ∣ x → ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x := by
  have t2 {k : ℕ} (h : ¬ 2 ∣ k) : φ (2 * k) = φ k := by
    simp [totient_mul ((Nat.Prime.coprime_iff_not_dvd prime_two).2 h)]
  have t3 {k : ℕ} (h : ¬ 3 ∣ k) : φ (3 * k) = 2 * φ k := by
    simp [totient_mul ((Nat.Prime.coprime_iff_not_dvd prime_three).2 h), totient_prime prime_three]
  have d2 {k : ℕ} (h : 2 ∣ k) : φ (2 * k) = 2 * φ k := totient_mul_of_prime_of_dvd prime_two h
  intro x hx h36
  by_cases h2 : 2 ∣ x
  · by_cases h4 : 4 ∣ x
    · by_cases h3 : 3 ∣ x
      · obtain ⟨j, rfl⟩ := h3
        exact ⟨2 * j, by omega, by omega, by rw [d2 (by omega), t3 (by omega)]⟩
      · obtain ⟨k, rfl⟩ := h2
        exact ⟨3 * k, by omega, by omega, by rw [d2 (by omega), t3 (by omega)]⟩
    · obtain ⟨k, rfl⟩ := h2
      exact ⟨k, by omega, by omega, (t2 (by omega)).symm⟩
  · exact ⟨2 * x, by omega, by omega, t2 h2⟩

end CarmichaelClassicalSteps

theorem OMA.solution : OMA.R_oeis_a378507_R1.H1 :=
  CarmichaelClassicalSteps.partner_of_not_dvd_36
