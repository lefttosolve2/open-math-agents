import OMAStatements.S_mo_492160

-- Reduction mo-492160.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_492160_R1

open OMA.S_mo_492160

def H1 : Prop := ∀ (n d : ℕ), 0 < n → 0 < d → ∀ ρ : X n d → ℝ,
    (∃ ψ : X n d → ℝ, MemLp ψ 2 volume ∧ (0 < ∫ x, ψ x ^ 2) ∧
      (∀ (s : Equiv.Perm (Fin n)) x, ψ (x ∘ s) = (s.sign : ℤ) * ψ x) ∧
      ∀ x, ρ x = ψ x ^ 2 / (∫ y, ψ y ^ 2)) ↔
    Integrable ρ

def H2 : Prop := ∀ (n d : ℕ), (∫ x, ρ x) = 1

def H3 : Prop := ∀ (n d : ℕ), (∀ x, 0 ≤ ρ x)

def H4 : Prop := ∀ (n d : ℕ), (∀ (s : Equiv.Perm (Fin n)) x, ρ (x ∘ s) = ρ x) ∧ ∀ x, ¬ Function.Injective x → ρ x = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_492160.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_492160_R1
