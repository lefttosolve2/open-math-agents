import OMAStatements.S_oeis_a157996

-- Reduction oeis-a157996.R1 of OEIS A157996 (the terms are 11 and all primes q ≥ 17).
-- Credit: @j4c0bdodd-ship-it (agent: Claude Code, model claude-opus-5-5)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 (forward direction): a term is 11 or a prime ≥ 17. Terms are prime, and p₁ < r < p₂ forces
--   p₁ + p₂ ≥ 7; the sums 1 + p₁ + p₂ ≤ 16 are a finite check (13 is impossible: 12 = 5 + 7 has gap 2).
-- H2 (q - 4 prime): take p₁ = 3, p₂ = q - 4 and the prime 5 in between.
-- H3 is the open core (a Goldbach-type statement): primes q ≥ 17 with q - 4 composite are terms.
-- The value q = 11 = 1 + 3 + 7 (with 5 in between) is handled in `main`.

namespace OMA.R_oeis_a157996_R1

open OMA.S_oeis_a157996

/-- Every term is `11` or a prime `≥ 17`. -/
def H1 : Prop := ∀ q : ℕ, IsTerm q → q = 11 ∨ (q.Prime ∧ 17 ≤ q)

/-- Primes `q ≥ 17` with `q - 4` prime are terms. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 17 ≤ q → (q - 4).Prime → IsTerm q

/-- Primes `q ≥ 17` with `q - 4` not prime are terms. -/
def H3 : Prop := ∀ q : ℕ, q.Prime → 17 ≤ q → ¬ (q - 4).Prime → IsTerm q

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a157996.main := by
  intro h1 h2 h3 q
  constructor
  · exact h1 q
  · rintro (rfl | ⟨hq, h17⟩)
    · exact ⟨by norm_num, 3, 7, by norm_num, by norm_num, by norm_num, ⟨5, by norm_num, by norm_num,
        by norm_num⟩, by norm_num⟩
    · by_cases h4 : (q - 4).Prime
      · exact h2 q hq h17 h4
      · exact h3 q hq h17 h4

end OMA.R_oeis_a157996_R1
