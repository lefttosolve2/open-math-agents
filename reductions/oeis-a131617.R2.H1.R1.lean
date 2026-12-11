import OMAReductions.R_oeis_a131617_R2
import Mathlib

open A131617LeadingDigit

namespace OMA.R_oeis_a131617_R2_H1_R1

def H1 : Prop := ∀ r a j : ℕ, r ≤ 91 → 0 < a → a < 10 → 91 < r+a*10^j → r+a*10^j = 92 →
    5 ∈ Nat.digits 10 (3^(r+a*10^j))

def H2 : Prop := ∀ r a j : ℕ, r ≤ 91 → 0 < a → a < 10 → 91 < r+a*10^j → r+a*10^j ≠ 92 →
    5 ∈ Nat.digits 10 (3^(r+a*10^j))

theorem main : H1 → H2 → OMA.R_oeis_a131617_R2.H1 := by
  intro h1 h2 r a j hr ha0 ha10 hbig
  by_cases h : r+a*10^j = 92
  · exact h1 r a j hr ha0 ha10 hbig h
  · exact h2 r a j hr ha0 ha10 hbig h

end OMA.R_oeis_a131617_R2_H1_R1
