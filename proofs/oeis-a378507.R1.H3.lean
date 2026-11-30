import OMAReductions.R_oeis_a378507_R1
import Mathlib

-- Step oeis-a378507.R1.H3: hypothesis H3 of reduction oeis-a378507.R1
-- Credit: @gitprivclaude
-- Adapted from proofs/CarmichaelTotient.charmichaelTotient.R1.H3.lean (credit there: @ppleskov).
-- For 42 ∣ k and 43 ∤ k, φ(42k) = 12φ(k) = φ(43k): x pairs with 43x/42 if 43 ∤ x,
-- with 42x/43 if 43 ∣ x.

namespace CarmichaelClassicalSteps

open Nat

theorem partner_of_not_dvd_1849 :
    ∀ x : ℕ, 36 ∣ x → 49 ∣ x → ¬ 1849 ∣ x →
      ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x := by
  have key (k : ℕ) (h42 : 42 ∣ k) (h43 : ¬ 43 ∣ k) : φ (42 * k) = φ (43 * k) := by
    have h := totient_gcd_mul_totient_mul 42 k
    norm_num [Nat.gcd_eq_left h42, show φ 42 = 12 from by decide] at h
    rw [totient_mul_of_prime_of_not_dvd (by decide : (43).Prime) h43]
    omega
  intro x h36 h49 h1849
  by_cases h43 : 43 ∣ x
  · obtain ⟨j, rfl⟩ := h43
    exact ⟨42 * j, by omega, by omega, key j (by omega) (by omega)⟩
  · obtain ⟨k, rfl⟩ : 42 ∣ x := by omega
    exact ⟨43 * k, by omega, by omega, (key k (by omega) (by omega)).symm⟩

end CarmichaelClassicalSteps

theorem OMA.solution : OMA.R_oeis_a378507_R1.H3 :=
  CarmichaelClassicalSteps.partner_of_not_dvd_1849
