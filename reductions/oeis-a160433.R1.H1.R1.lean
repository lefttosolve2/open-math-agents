import OMAReductions.R_oeis_a160433_R1

/-!
# A prime-counting reduction for A160433

If a prime exceeds `n!+1` by a composite number, the least prime divisor
of that difference must itself exceed `n`. The square of the first
prime above `n` therefore gives an interval where every prime has a prime
offset. To exclude a first composite offset at index one, it remains
to treat the indices for which this interval has no prime.
-/

namespace OMA.R_oeis_a160433_R1_H1_R1

open OMA.S_oeis_a160433

/-- The minimum is attained and follows all primes below the square threshold. -/
def H1 : Prop :=
  ∀ n : ℕ, let q := Nat.nth Nat.Prime (Nat.primeCounting n)
    (1 ≤ a n ∧ ¬ (primeAfter n (a n) - n.factorial).Prime) ∧
    Nat.primeCounting' (n.factorial + q ^ 2) + 1 ≤
      Nat.primeCounting (n.factorial + 1) + a n

/-- If the short interval is empty, the very first prime still has a prime offset. -/
def H2 : Prop :=
  ∀ n : ℕ, let q := Nat.nth Nat.Prime (Nat.primeCounting n)
    Nat.primeCounting' (n.factorial + q ^ 2) =
    Nat.primeCounting (n.factorial + 1) → (primeAfter n 1 - n.factorial).Prime

theorem main : H1 → H2 → OMA.R_oeis_a160433_R1.H1 := by
  intro bound remaining n
  let q := Nat.nth Nat.Prime (Nat.primeCounting n)
  obtain ⟨⟨positive, composite⟩, countBound⟩ := bound n
  change Nat.primeCounting' (n.factorial + q ^ 2) + 1 ≤
    Nat.primeCounting (n.factorial + 1) + a n at countBound
  have hp : q.Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have sq : 2 ≤ q ^ 2 :=
    (by decide : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hp.two_le 2)
  have ordered : Nat.primeCounting (n.factorial + 1) ≤
      Nat.primeCounting' (n.factorial + q ^ 2) :=
    Nat.monotone_primeCounting' (by omega : n.factorial + 1 + 1 ≤ _)
  by_cases same : Nat.primeCounting' (n.factorial + q ^ 2) =
      Nat.primeCounting (n.factorial + 1)
  · by_contra! h
    have ha : a n = 1 := by omega
    apply composite
    rw [ha]
    exact remaining n same
  · omega

end OMA.R_oeis_a160433_R1_H1_R1
