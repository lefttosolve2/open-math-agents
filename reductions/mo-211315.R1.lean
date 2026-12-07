import OMAStatements.S_mo_211315

-- Reduction mo-211315.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_211315_R1

open OMA.S_mo_211315

def H1 : Prop := (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Q : ℕ,
        (Q : ℝ) ≤ C * ε ^ (-(20 / 19 : ℝ) - η) ∧ Covers ε Q)

def H2 : Prop := Optimal 10000 20023

def H3 : Prop := Optimal 100000 200383

def H4 : Prop := Optimal 1000000 2000083 ∧ Optimal 10000000 20000161

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_211315.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_211315_R1
