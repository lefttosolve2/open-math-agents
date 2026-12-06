import OMAStatements.S_mo_443344

-- Reduction mo-443344.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_443344_R1

open OMA.S_mo_443344

def H1 : Prop := (∀ n N : ℕ, 1 ≤ n → 2 ≤ N → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 2 →
      1 - (N.choose 2 : ℝ) * Real.exp (-2 * (n : ℝ) * (1 / 2 - γ) ^ 2) ≤ minGapProb N n γ)

def H2 : Prop := (∀ n N : ℕ, 1 ≤ n → 2 ≤ N → ∀ γ : ℝ, 0 < γ → γ < 1 / 2 →
      1 - (N.choose 2 : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (1 - binaryEntropy γ)) ≤ minGapProb N n γ)

def H3 : Prop := (∀ n N : ℕ, 1 ≤ n → 2 ≤ N → ∀ γ : ℝ, 0 < γ → γ < 1 →
      minGapProb N n γ ≤ (1 - pairTailProb n γ) ^ (N - 1) ∧
      (0 < (N.choose 2 : ℝ) * pairTailProb n γ →
        minGapProb N n γ ≤ 1 / ((N.choose 2 : ℝ) * pairTailProb n γ)))

def H4 : Prop := (∀ γ c α : ℝ, 0 < γ → γ < 1 → 0 < c → 0 < α → α ≤ 1 →
      (Filter.liminf (fun n : ℕ => minGapProb (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ α))) n γ)
          Filter.atTop = 0 ↔
        1 / 2 ≤ γ ∨ (α = 1 ∧ (1 - binaryEntropy γ) / 2 < c)) ∧
      (Filter.limsup (fun n : ℕ => minGapProb (Nat.ceil ((2 : ℝ) ^ (c * (n : ℝ) ^ α))) n γ)
          Filter.atTop = 1 ↔
        γ < 1 / 2 ∧ (α < 1 ∨ c ≤ (1 - binaryEntropy γ) / 2)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_443344.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_443344_R1
