import OMAStatements.S_mo_234405

-- Reduction mo-234405.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_234405_R1

open OMA.S_mo_234405

def H1 : Prop := ∀ (K : Type) [RCLike K] (n : ℕ), 1 ≤ n →
      (∀ t : Fin n → Fin n → Fin n → Fin n → K, (matM t).rank = 0 ↔ (matN t).rank = 0)

def H2 : Prop := ∀ (K : Type) [RCLike K] (n : ℕ), ∀ R1 : ℕ, 1 ≤ R1 → R1 ≤ n ^ 2 →
        IsGreatest {r : ℕ | ∃ t : Fin n → Fin n → Fin n → Fin n → K,
            (matM t).rank = R1 ∧ (matN t).rank = r} (n ^ 2)

def H3 : Prop := ∀ (K : Type) [RCLike K] (n : ℕ), ((∃ a b : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ a * b = R1) →
          IsLeast {r : ℕ | ∃ t : Fin n → Fin n → Fin n → Fin n → K,
            (matM t).rank = R1 ∧ (matN t).rank = r} 1)

def H4 : Prop := ∀ (K : Type) [RCLike K] (n : ℕ), ((¬ ∃ a b : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ a * b = R1) →
          IsLeast {r : ℕ | ∃ t : Fin n → Fin n → Fin n → Fin n → K,
            (matM t).rank = R1 ∧ (matN t).rank = r} 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_234405.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_234405_R1
