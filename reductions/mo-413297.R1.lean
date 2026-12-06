import OMAStatements.S_mo_413297

-- Reduction mo-413297.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_413297_R1

open OMA.S_mo_413297

def H1 : Prop := (∀ m : ℕ, 0 < m → ∃ p : ℕ, IsEventualPeriod m p)

def H2 : Prop := IsLeast {p : ℕ | IsEventualPeriod 2 p} 1

def H3 : Prop := IsLeast {p : ℕ | IsEventualPeriod 3 p} 1

def H4 : Prop := IsLeast {p : ℕ | IsEventualPeriod 5 p} 34

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_413297.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_413297_R1
