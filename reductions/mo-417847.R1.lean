import OMAStatements.S_mo_417847

-- Reduction mo-417847.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_417847_R1

open OMA.S_mo_417847

def H1 : Prop := IsOpen domain

def H2 : Prop := (∀ t : ℂ, ‖t‖ ≤ 1 →
    (∀ n, DifferentiableOn ℂ (system t n) domain) ∧
    (∀ n z, ‖system t n z‖ ≤ (1 / 2 : ℝ) ^ n))

def H3 : Prop := (∀ (t : ℂ) (d : ℕ → ℂ) (z : ℂ), z ∈ domain →
    Summable (fun n => d n * system t n z))

def H4 : Prop := (∀ d : ℕ → ℂ, solves 0 d ↔ ∀ n : ℕ, n ≠ 0 → d n = 0) ∧ (∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧
    let t : ℂ := 1 / (m : ℂ)
    ‖t‖ ≤ 1 ∧
    (∀ n z, ‖system t n z - system 0 n z‖ < ε) ∧
    (∀ d : ℕ → ℂ, solves t d ↔ d = 0))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_417847.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_417847_R1
