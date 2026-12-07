import OMAStatements.S_mo_498565

-- Reduction mo-498565.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_498565_R1

open OMA.S_mo_498565

def H1 : Prop := IsGreatest {m : ℕ | ∃ σ : Equiv.Perm (Fin 8), (∀ i, σ i ≠ i) ∧ extCount 8 σ = m} 4752

def H2 : Prop := IsLeast {m : ℕ | ∃ σ : Equiv.Perm (Fin 8), (∀ i, σ i ≠ i) ∧ extCount 8 σ = m} 4738

def H3 : Prop := (∀ σ : Equiv.Perm (Fin 8), (∀ i, σ i ≠ i) → σ.cycleType = {2, 2, 2, 2} →
      extCount 8 σ = 4752)

def H4 : Prop := (∀ σ : Equiv.Perm (Fin 8), (∀ i, σ i ≠ i) →
      (σ.cycleType = {8} ∨ σ.cycleType = {5, 3}) → extCount 8 σ = 4738) ∧ (∀ σ τ : Equiv.Perm (Fin 7), (∀ i, σ i ≠ i) → (∀ i, τ i ≠ i) →
      σ.cycleType = {4, 3} → τ.cycleType = {7} →
      (∀ ρ : Equiv.Perm (Fin 7), (∀ i, ρ i ≠ i) → extCount 7 σ ≤ extCount 7 ρ) ∧
      extCount 7 σ < extCount 7 τ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_498565.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_498565_R1
