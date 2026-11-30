import FormalConjectures.ErdosProblems.«396»

/-! Reduction of Erdős Problem 396 by induction on the falling-factorial length.  The length-one
case is the base input; the remaining input is a uniform window-extension principle producing a
central-binomial witness for length `k + 2` from one for length `k + 1`.  This is complementary
to the small-case split R1 and the square sieve R2. -/

namespace OMA.R_Erdos396_erdos_396_R12

/-- Base case: a central-binomial witness for the length-one falling factorial. -/
def H1 : Prop :=
  ∃ n : ℕ, Nat.descFactorial n 1 ∣ Nat.centralBinom n

/-- Window-extension lifting: from a central-binomial witness for the falling factorial of
length `k + 1`, one can produce a witness for length `k + 2`. -/
def H2 : Prop :=
  ∀ k : ℕ,
    (∃ n : ℕ, Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n) →
    ∃ n : ℕ, Nat.descFactorial n (k + 2) ∣ Nat.centralBinom n

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  intro hbase hstep k
  induction k with
  | zero => simpa [H1] using hbase
  | succ k ih => exact hstep k ih

end OMA.R_Erdos396_erdos_396_R12
