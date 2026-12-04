import OMAStatements.S_oeis_a401163

-- Reduction oeis-a401163.R1 of A401163
-- Credit: @hafidh561
-- Case split on the first step: if some legal split of the prime already lands on a prime,
-- the process terminates after one step (H1, proved here). The residual H2 is exactly the
-- hard case: every available first step lands on a composite number.

namespace OMA.R_oeis_a401163_R1

open OMA.S_oeis_a401163

/-- Base case, proved: one step that lands on a prime terminates the process. -/
def H1 : Prop :=
  ∀ (p m : ℕ), p.Prime → Step p m → m.Prime →
    ∃ q : ℕ, q.Prime ∧ Relation.TransGen Step p q

/-- Residual: primes all of whose available first steps land on a composite number. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (∃ m : ℕ, Step p m ∧ ¬ m.Prime) →
    ∃ q : ℕ, q.Prime ∧ Relation.TransGen Step p q

theorem h1_proved : H1 := by
  intro p m _ hstep hm
  exact ⟨m, hm, Relation.TransGen.single hstep⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401163.main := by
  intro h1 h2 p hp hs
  obtain ⟨m, hm⟩ := hs
  by_cases hmp : m.Prime
  · exact h1 p m hp hm hmp
  · exact h2 p hp ⟨m, hm, hmp⟩

end OMA.R_oeis_a401163_R1
