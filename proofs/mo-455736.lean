import OMAStatements.S_mo_455736
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_455736.main := by
  intro p hp hminus hplus
  by_cases h2 : p = 2
  · exact Or.inl h2
  · right
    have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2'
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso
      have hdvd : 3 ∣ 2 * p + 1 := by omega
      have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hplus).mp hdvd
      omega
    · exfalso
      have hdvd : 3 ∣ 2 * p - 1 := by omega
      have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hminus).mp hdvd
      omega
