import OMAStatements.S_oeis_a117098

open OMA.S_oeis_a117098

/-- The composite number `18 = 2 * 9` belongs to `A 2` but not to `A 3`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a117098.main) := by
  intro h
  have next_eq (n p : ℕ) : nextPrime n = p ↔
      (n ≤ p ∧ p.Prime) ∧ ∀ k < p, ¬ (n ≤ k ∧ k.Prime) := Nat.find_eq_iff _
  have h2 := (next_eq 2 2).2 (by decide)
  have h3 := (next_eq 3 3).2 (by decide)
  have h18 := (next_eq 18 19).2 (by decide)
  have h36 := (next_eq 36 37).2 (by decide)
  have h54 := (next_eq 54 59).2 (by decide)
  have hin : 18 ∈ A 2 := by
    change 0 < 18 ∧ nextPrime 36 < nextPrime 2 * nextPrime 18
    rw [h36, h2, h18]
    decide
  have hout : 18 ∉ A 3 := by
    change ¬ (0 < 18 ∧ nextPrime 54 < nextPrime 3 * nextPrime 18)
    rw [h54, h3, h18]
    decide
  exact hout (h.1 2 3 (by decide) (by decide) (by decide) hin)
