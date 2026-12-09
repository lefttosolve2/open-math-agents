import OMAReductions.R_oeis_a348429_R1_H2_R1

/-! A base in this family has even trailing digit. At the specified
scale the leading digit of its power is one. -/

namespace OMA.R_oeis_a348429_R1_H2_R1_H1_R1

open OMA.S_oeis_a348429

def H1 : Prop :=
  ∀ j k r : ℕ, 5 ≤ k → k ≤ j → r ≤ 8 → Even r →
    ¬ IsPalindrome ((10^j+r)^k)

def H2 : Prop :=
  ∀ m k : ℕ, 25 < m → 5 ≤ k → ¬ 10 ∣ m →
    (¬ ∃ j r : ℕ, k ≤ j ∧ r ≤ 8 ∧ Even r ∧ m = 10^j+r) →
    ¬ IsPalindrome (m^k)

theorem main : H1 → H2 → OMA.R_oeis_a348429_R1_H2_R1.H1 := by
  intro near other m k hm hk ht
  by_cases h : ∃ j r : ℕ, k ≤ j ∧ r ≤ 8 ∧ Even r ∧ m = 10^j+r
  · obtain ⟨j,r,hj,hr,he,rfl⟩ := h
    exact near j k r hk hj hr he
  · exact other m k hm hk ht h

end OMA.R_oeis_a348429_R1_H2_R1_H1_R1
