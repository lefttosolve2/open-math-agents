import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H1_R1

/-! Split the higher three-valuation case (9 | m + 6) into four balanced
subcases by divisibility of the anchor m + 6 by 5, 7, and 11.
Credits: follows the reduction pattern of oeis-a340230.R1.H2.R1.H3.R1.H1.R1
and oeis-a340230.R1.H2.R1.H3.R1.H2.R1. -/

namespace OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H1_R1_H3_R1
open OMA.S_oeis_a340230

def H1 : Prop := ∀ m : ℕ, 5 ∣ m + 6 → 11 ∣ m + 6 → 1 < (m + 6).factorization 3 →
  0 < m → m % 8 = 5 → m.divisors.card = 4 → Good 7 m → 213536830501 ≤ m

def H2 : Prop := ∀ m : ℕ, 5 ∣ m + 6 → 7 ∣ m + 6 → ¬11 ∣ m + 6 →
  1 < (m + 6).factorization 3 → 0 < m → m % 8 = 5 →
  m.divisors.card = 4 → Good 7 m → 213536830501 ≤ m

def H3 : Prop := ∀ m : ℕ, 5 ∣ m + 6 → ¬7 ∣ m + 6 → ¬11 ∣ m + 6 →
  1 < (m + 6).factorization 3 → 0 < m → m % 8 = 5 →
  m.divisors.card = 4 → Good 7 m → 213536830501 ≤ m

def H4 : Prop := ∀ m : ℕ, ¬5 ∣ m + 6 → 1 < (m + 6).factorization 3 →
  0 < m → m % 8 = 5 → m.divisors.card = 4 → Good 7 m → 213536830501 ≤ m

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 m hv3 hm h8 ht good
  by_cases hd5 : 5 ∣ m + 6
  · by_cases hd11 : 11 ∣ m + 6
    · exact h1 m hd5 hd11 hv3 hm h8 ht good
    · by_cases hd7 : 7 ∣ m + 6
      · exact h2 m hd5 hd7 hd11 hv3 hm h8 ht good
      · exact h3 m hd5 hd7 hd11 hv3 hm h8 ht good
  · exact h4 m hd5 hv3 hm h8 ht good

end OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H1_R1_H3_R1
