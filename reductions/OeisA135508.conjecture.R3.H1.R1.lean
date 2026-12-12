import OMAReductions.R_OeisA135508_conjecture_R3

-- Reduction OeisA135508.conjecture.R3.H1.R1 of step OeisA135508.conjecture.R3.H1
-- Credit: @para1lel

namespace OMA.R_OeisA135508_conjecture_R3_H1_R1

/-- A finite interval of prime moduli, with explicit prime witnesses. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ 4096 →
  ∃ s : ℕ, s.Prime ∧ 5 < s ∧ s % 3 = 2 ∧ s < q^4 ∧ q ∣ s+2

/-- Exact multiplier sieve. For each trial prime there is a single forbidden residue
of k, since primes dividing 6q have already been removed. The square cutoff keeps
a candidate that equals the trial prime itself. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 4096 < q →
  ((∃ s : ℕ, s.Prime ∧ 5 < s ∧ s % 3 = 2 ∧ s < q^4 ∧ q ∣ s+2) ↔
    ∃ k : ℕ, let m := 6*k + q%6
      m ≤ q^3 ∧ ∀ p : ℕ, p.Prime → 5 ≤ p → p ≠ q → p < q^2 → p^2 ≤ m*q-2 →
        ¬ (6*q*k+(q%6)*q ≡ 2 [MOD p]))

/-- An index escapes the small-prime covering congruences before the deadline. -/
def H3 : Prop := ∀ q : ℕ, q.Prime → 4096 < q →
  ∃ k : ℕ, let m := 6*k + q%6
    m ≤ q^3 ∧ ∀ p : ℕ, p.Prime → 5 ≤ p → p ≠ q → p < q^2 → p^2 ≤ m*q-2 →
      ¬ (6*q*k+(q%6)*q ≡ 2 [MOD p])

theorem main : H1 → H2 → H3 → OMA.R_OeisA135508_conjecture_R3.H1 := by
  intro small sieve escape q hq h5
  by_cases h : q ≤ 4096
  · exact small q hq h5 h
  · exact (sieve q hq (by omega)).mpr (escape q hq (by omega))

end OMA.R_OeisA135508_conjecture_R3_H1_R1
