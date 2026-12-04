import OMAReductions.R_oeis_a320574_R1_H2_R1
import Mathlib

-- Credit: @mbilenko03
-- Finite boards 6 ≤ n ≤ 13 are kernel certificates (three steps, split so each
-- file stays inside the checker time limit). n ≥ 14 is the remaining tail.

namespace OMA.R_oeis_a320574_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 11 → ∀ σ : Equiv.Perm (Fin n),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

def H2 : Prop :=
  ∀ σ : Equiv.Perm (Fin 12),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ x y : Fin 12, x ≠ y ∧
        (∀ i : Fin 12, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin 12) =>
          (Finset.univ.filter (fun p : Fin 12 × Fin 12 => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

def H3 : Prop :=
  ∀ σ : Equiv.Perm (Fin 13),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ x y : Fin 13, x ≠ y ∧
        (∀ i : Fin 13, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin 13) =>
          (Finset.univ.filter (fun p : Fin 13 × Fin 13 => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

def H4 : Prop :=
  ∀ n : ℕ, 14 ≤ n → ∀ σ : Equiv.Perm (Fin n),
    Fin.revPerm * σ * Fin.revPerm = σ →
      ∃ x y : Fin n, x ≠ y ∧
        (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
        let colors := fun τ : Equiv.Perm (Fin n) =>
          (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
            (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
        4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a320574_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn σ hσ
  have hsplit : n ≤ 11 ∨ n = 12 ∨ n = 13 ∨ 14 ≤ n := by omega
  rcases hsplit with h | h | h | h
  · exact h1 n hn h σ hσ
  · subst h
    exact h2 σ hσ
  · subst h
    exact h3 σ hσ
  · exact h4 n h σ hσ

end OMA.R_oeis_a320574_R1_H2_R1_H2_R1
