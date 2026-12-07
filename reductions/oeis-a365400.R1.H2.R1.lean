import OMAReductions.R_oeis_a365400_R1

/-!
The finite witness at 31957 has π(31957)+64 elements.
All primes beyond the end of that witness can be appended in order,
since their totients equal the preceding integers. This proves
the conjectured lower bound for all subsequent indices.
-/

namespace OMA.R_oeis_a365400_R1_H2_R1

open OMA.S_oeis_a365400

/-- Extend the finite lower witness by the later prime indices. -/
def H1 : Prop :=
  ∀ n : ℕ, 31957 ≤ n → Nat.primeCounting n + 64 ≤ phiLNDS n

/-- The remaining upper bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 40000 < n → phiLNDS n ≤ Nat.primeCounting n + 64

theorem main : H1 → H2 → OMA.R_oeis_a365400_R1.H2 := by
  intro lower upper n hn
  exact le_antisymm (upper n hn) (lower n (by omega))

end OMA.R_oeis_a365400_R1_H2_R1
