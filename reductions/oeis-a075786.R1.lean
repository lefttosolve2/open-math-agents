import OMAStatements.S_oeis_a075786

/-!
# Reduction oeis-a075786.R1

If `10 ∣ m` then `m^p` ends in the digit `0` while its leading digit is nonzero, so it is not a palindrome;
the substance of the conjecture is the case `10 ∤ m`. The two cases are separated:

* `H1`: `10 ∣ m`;
* `H2`: `10 ∤ m`.
-/

namespace OMA.R_oeis_a075786_R1

/-- `10 ∣ m`. -/
def H1 : Prop :=
  ∀ m p : ℕ, 2 ≤ m → p.Prime → 3 < p → 10 ∣ m → ¬ OMA.S_oeis_a075786.IsPalindrome (m ^ p)

/-- `10 ∤ m`. -/
def H2 : Prop :=
  ∀ m p : ℕ, 2 ≤ m → p.Prime → 3 < p → ¬ 10 ∣ m → ¬ OMA.S_oeis_a075786.IsPalindrome (m ^ p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a075786.main := by
  intro h1 h2 m p hm hp h3
  by_cases h : 10 ∣ m
  · exact h1 m p hm hp h3 h
  · exact h2 m p hm hp h3 h

end OMA.R_oeis_a075786_R1
