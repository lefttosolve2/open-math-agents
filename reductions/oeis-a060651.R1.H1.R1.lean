import OMAReductions.R_oeis_a060651_R1

/-!
The least prime in a nonempty residue class bounds the least prime in the
full family. The remaining case concerns which class numbers are realized,
because an empty family has natural infimum zero.
-/

namespace OMA.R_oeis_a060651_R1_H1_R1

open OMA.S_oeis_a060651

/-- If the restricted sequence has a witness, both minima are positive and ordered. -/
def H1 : Prop := ∀ n : ℕ, c n ≠ 0 → a n ≠ 0 ∧ a n ≤ c n

/-- A class number realized by an odd prime is also realized by a prime congruent to seven modulo eight. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → a n ≠ 0 → c n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a060651_R1.H1 := by
  intro ordered realized n hn
  by_cases ha : a n = 0
  · rw [ha]
    exact Nat.zero_le _
  · exact (ordered n (realized n hn ha)).2

end OMA.R_oeis_a060651_R1_H1_R1
