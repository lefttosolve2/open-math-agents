import OMAStatements.S_mo_480800

-- Reduction mo-480800.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_480800_R1

open OMA.S_mo_480800

def H1 : Prop := ∀ n : ℕ, echoLaw n = answerLaw n

def H2 : Prop := ∀ n : ℕ, (derivative (echoLaw n)).eval 1 = meanAnswer n

def H3 : Prop := ∀ n : ℕ, (let m := medianAnswer (answerLaw n)
     1 / 2 ≤ cumulative (echoLaw n) m ∧
       ∀ j < m, cumulative (echoLaw n) j < 1 / 2)

def H4 : Prop := ∀ n : ℕ, ∀ m : ℕ, m ∈ modeAnswers (answerLaw n) ↔ ∀ j : ℕ, (echoLaw n).coeff j ≤ (echoLaw n).coeff m

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_480800.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_480800_R1
