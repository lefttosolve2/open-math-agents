import OMAReductions.R_SternPrime_stern_primes_finite_R1
import Mathlib

-- Proof of SternPrime.stern_primes_finite.R1.H1
-- Credit: @DiscoCharlie

open SternPrime

namespace OMA.P_SternPrime_stern_primes_finite_R1_H1

private lemma mod_three_obstruction {q p b : ℕ} (hp : p.Prime)
    (heq : q = p + 2 * b ^ 2) (hq3 : q % 3 = 2) :
    p = 3 ∨ 3 ∣ b := by
  by_cases h3b : 3 ∣ b
  · exact Or.inr h3b
  · left
    have hb_mod : b % 3 = 1 ∨ b % 3 = 2 := by omega
    have hb2 : b ^ 2 % 3 = 1 := by
      rw [sq, Nat.mul_mod]
      rcases hb_mod with h | h <;> rw [h] <;> decide
    have h2b2 : (2 * b ^ 2) % 3 = 2 := by
      rw [Nat.mul_mod, hb2]
    have hp3 : 3 ∣ p := by omega
    rcases (Nat.dvd_prime hp).mp hp3 with h | h
    · omega
    · exact h.symm

theorem proof : OMA.R_SternPrime_stern_primes_finite_R1.H1 := by
  constructor
  · intro hfin
    obtain ⟨N, hN⟩ := hfin.bddAbove
    refine ⟨N, fun q hq hqp => ?_⟩
    have hnot : ¬ IsSternPrime q := by
      intro hs
      have hle : q ≤ N := hN hs
      omega
    have hhas : HasPrimePlusTwiceSquare q := by
      by_contra hno
      exact hnot ⟨hqp, hno⟩
    obtain ⟨p, b, hp, hb1, heq⟩ := hhas
    have hlt : 2 * b ^ 2 < q := by
      have := hp.pos
      omega
    have hp_sub : q - 2 * b ^ 2 = p := by omega
    refine ⟨b, hb1, hlt, ?_, ?_⟩
    · rwa [hp_sub]
    · intro hq3
      rw [hp_sub]
      exact mod_three_obstruction hp heq hq3
  · rintro ⟨N, hN⟩
    refine (Set.finite_Iic N).subset fun q hq => ?_
    change q ≤ N
    by_contra hgt
    push_neg at hgt
    obtain ⟨b, hb1, hlt, hpp, _⟩ := hN q hgt hq.1
    exact hq.2 ⟨q - 2 * b ^ 2, b, hpp, hb1, by omega⟩

end OMA.P_SternPrime_stern_primes_finite_R1_H1

theorem OMA.solution : OMA.R_SternPrime_stern_primes_finite_R1.H1 :=
  OMA.P_SternPrime_stern_primes_finite_R1_H1.proof
