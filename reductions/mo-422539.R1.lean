import OMAStatements.S_mo_422539

-- Reduction mo-422539.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_422539_R1

open OMA.S_mo_422539

def H1 : Prop := ∀ a : ℕ → ℂ, (∀ n, bind₁ (triangular a) (triangular a n) = X n)

def H2 : Prop := ∀ a : ℕ → ℂ, (∀ n, (triangular a n).totalDegree ≤ n+1 ∧
        (∀ j ∈ (triangular a n).vars, j ≤ n) ∧
        IsWeightedHomogeneous (fun j => j + 1) (triangular a n) (n + 1))

def H3 : Prop := ∀ a : ℕ → ℂ, (∀ n, triangular a (n+1) ≠ X (n+1))

def H4 : Prop := ∀ a : ℕ → ℂ, Function.Involutive (bind₁ (triangular a))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_422539.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_422539_R1
