import OMAStatements.S_mo_482122

-- Reduction mo-482122.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_482122_R1

open OMA.S_mo_482122

def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
      (∀ (w : Matrix (Fin n) (Fin n) ℂ) (z : ℂ), w ∈ SU n → ‖z‖ = 1 →
        ψ w z ∈ Matrix.unitaryGroup (Fin n) ℂ)

def H2 : Prop := ∀ n : ℕ, (∀ (w w' : Matrix (Fin n) (Fin n) ℂ) (z z' : ℂ), ψ (w * w') (z * z') = ψ w z * ψ w' z')

def H3 : Prop := ∀ n : ℕ, (∀ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ w z, w ∈ SU n ∧ ‖z‖ = 1 ∧ ψ w z = U)

def H4 : Prop := ∀ n : ℕ, (∀ (w : Matrix (Fin n) (Fin n) ℂ) (z : ℂ), w ∈ SU n → ‖z‖ = 1 →
        (ψ w z = 1 ↔ z ^ n = 1 ∧ w = z • 1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_482122.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_482122_R1
