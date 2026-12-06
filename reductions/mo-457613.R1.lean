import OMAStatements.S_mo_457613

-- Reduction mo-457613.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_457613_R1

open OMA.S_mo_457613

def H1 : Prop := (∀ n ≤ 5, ∀ H ≤ 8, gamma H n = (table.getD n []).getD H 0)

def H2 : Prop := ∀ n : ℕ, (gamma 1 n : ℚ) = 1

def H3 : Prop := (gamma 2 n : ℚ) = (n : ℚ)

def H4 : Prop := (gamma 3 n : ℚ) = ((n : ℚ) - 1) * n / 2 ∧ (gamma 4 n : ℚ) = ((n : ℚ) - 1) ^ 2 * n / 2 ∧ (gamma 5 n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 1) ^ 2 * n / 4 ∧ (gamma 6 n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 1) * n * (8 * (n : ℚ) ^ 2 - 21 * n + 11) / 40 ∧ (gamma 7 n : ℚ) = ((n : ℚ) - 2) * ((n : ℚ) - 1) * n * (14 * (n : ℚ) ^ 3 - 69 * (n : ℚ) ^ 2 + 100 * n - 37) / 120

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_457613.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_457613_R1
