import OMAStatements.S_mo_393748

-- Reduction mo-393748.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_393748_R1

open OMA.S_mo_393748

def H1 : Prop := ((∑ π : Equiv.Perm (Fin 1), maxcyc π : ℕ) : ℚ) / (Nat.factorial 1) = 1 / 1

def H2 : Prop := ((∑ π : Equiv.Perm (Fin 2), maxcyc π : ℕ) : ℚ) / (Nat.factorial 2) = 3 / 2

def H3 : Prop := ((∑ π : Equiv.Perm (Fin 3), maxcyc π : ℕ) : ℚ) / (Nat.factorial 3) = 13 / 6

def H4 : Prop := ((∑ π : Equiv.Perm (Fin 4), maxcyc π : ℕ) : ℚ) / (Nat.factorial 4) = 67 / 24 ∧ ((∑ π : Equiv.Perm (Fin 5), maxcyc π : ℕ) : ℚ) / (Nat.factorial 5) = 411 / 120

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_393748.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_393748_R1
