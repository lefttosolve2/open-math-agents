import OMAStatements.S_mo_422652

-- Reduction mo-422652.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_422652_R1

open OMA.S_mo_422652

def H1 : Prop := (∀ a : ℝ, p a 0 = 0 ∧ p a 1 = 0 ∧
      (-deriv (deriv (p a)) (1/2) = 2 ↔ a = 1))

def H2 : Prop := (∀ x : ℝ, -deriv (deriv (p 1)) x = 2)

def H3 : Prop := ∀ n : ℕ, 2 ≤ n → v n 0 = 0

def H4 : Prop := v n n = 0 ∧ (∀ i : ℕ, i+2 ≤ n → 2*v n (i+1)-v n i-v n (i+2) = 2/(n:ℝ)^2) ∧ (∀ i : ℕ, i < n → ∀ t ∈ Set.Icc (0:ℝ) 1,
        |p 1 (((i:ℝ)+t)/n) - elem n i t| ≤ 1/(4*(n:ℝ)^2)) ∧ |p 1 ((1/2:ℝ)/n) - elem n 0 (1/2)| = 1/(4*(n:ℝ)^2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_422652.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_422652_R1
