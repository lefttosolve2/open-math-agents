import OMAReductions.R_oeis_a320447_R1

namespace OMA.R_oeis_a320447_R1_H2_R1

open OMA.S_oeis_a320447

/-- Restrict odd candidates to two simultaneous primes and one residue class modulo 12. -/
def H1 : Prop :=
  ∀ n : ℕ, 210 < n → Odd n → n ∈ a320447Set →
    (n / 2).Prime ∧ (n - 2).Prime ∧ n % 12 = 3

/-- The possible even terms and the remaining odd candidates. -/
def H2 : Prop :=
  ∀ n : ℕ, 210 < n → (Even n ∨ ((n / 2).Prime ∧ (n - 2).Prime ∧ n % 12 = 3)) →
    n ∉ a320447Set

theorem main : H1 → H2 → OMA.R_oeis_a320447_R1.H2 := by
  intro necessary residual n hn hm
  rcases Nat.even_or_odd n with he | ho
  · exact residual n hn (Or.inl he) hm
  · exact residual n hn (Or.inr (necessary n hn ho hm)) hm

end OMA.R_oeis_a320447_R1_H2_R1
