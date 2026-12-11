import OMAReductions.R_oeis_a131617_R2
import Mathlib

open A131617LeadingDigit

namespace OMA.R_oeis_a131617_R2_H2_R1

def H1 : Prop := ∀ r a j : ℕ, 91 < r → r = 92 → r < 10^j → 2 ≤ j → 0 < a → a < 10 →
    5 ∈ Nat.digits 10 (3^r) → (∀ p < j+1, 3^r/10^p%10 ≠ 5) →
    5 ∈ Nat.digits 10 (3^(r+a*10^j))

def H2 : Prop := ∀ r a j : ℕ, 91 < r → r ≠ 92 → r < 10^j → 2 ≤ j → 0 < a → a < 10 →
    5 ∈ Nat.digits 10 (3^r) → (∀ p < j+1, 3^r/10^p%10 ≠ 5) →
    5 ∈ Nat.digits 10 (3^(r+a*10^j))

theorem main : H1 → H2 → OMA.R_oeis_a131617_R2.H2 := by
  intro h1 h2 r a j hr hrj h1j h2j ha0 h5 hp
  by_cases h : r = 92
  · exact h1 r a j hr h hrj h1j h2j ha0 h5 hp
  · exact h2 r a j hr h hrj h1j h2j ha0 h5 hp

end OMA.R_oeis_a131617_R2_H2_R1
