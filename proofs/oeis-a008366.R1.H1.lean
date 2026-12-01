import OMAReductions.R_oeis_a008366_R1

-- Step oeis-a008366.R1.H1: hypothesis H1 of reduction oeis-a008366.R1
-- For n > 1, 17 <= minFac n iff no p in [2,16] divides n; the remaining finite check n <= 100 is by decide.

open OMA.S_oeis_a008366

theorem OMA.solution : OMA.R_oeis_a008366_R1.H1 := by
  have hmf : ∀ n : ℕ, 1 < n → (17 ≤ Nat.minFac n ↔ ∀ p < 17, 1 < p → ¬ p ∣ n) := by
    intro n hn
    constructor
    · intro h p hp hp1 hd
      have := Nat.minFac_le_of_dvd hp1 hd
      omega
    · intro h
      by_contra hc
      push Not at hc
      exact h _ hc (Nat.minFac_prime (by omega)).one_lt (Nat.minFac_dvd n)
  have key : ∀ n < 101, 1 < n → (((n ∣ ∑ k ∈ Finset.Icc 1 n, k ^ 10 ∧ n ∣ ∑ k ∈ Finset.Icc 1 n, k ^ 12) ↔ ∀ p < 17, 1 < p → ¬ p ∣ n)) := by
    decide
  intro n hn1 hn2
  rw [hmf n hn1]
  exact key n (by omega) hn1
