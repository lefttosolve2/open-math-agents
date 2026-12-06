import OMAStatements.S_mo_201816

-- Reduction mo-201816.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_201816_R1

open OMA.S_mo_201816

def H1 : Prop := (∀ p₁ p₂ : ℝ, 1 < p₁ → 1 < p₂ →
      let q := max 2 (max p₁ p₂)
      ∃ c : ℝ, 0 < c ∧ ∀ (m n : ℕ) (X Y : Fin m → Fin n → ℝ),
        mixedNorm p₁ p₂ (fun i j => (X i j + Y i j) / 2) ^ q +
          c * mixedNorm p₁ p₂ (fun i j => (X i j - Y i j) / 2) ^ q ≤
          (mixedNorm p₁ p₂ X ^ q + mixedNorm p₁ p₂ Y ^ q) / 2)

def H2 : Prop := (∀ p₁ p₂ : ℝ, 1 < p₁ → 1 < p₂ →
      let q := max 2 (max p₁ p₂)
      ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ 2 → C * ε ^ q ≤ modulusOfConvexity m n p₁ p₂ ε)

def H3 : Prop := (∀ (m n : ℕ), 2 ≤ m → 2 ≤ n → ∀ p₁ p₂ : ℝ, 1 < p₁ → 1 < p₂ →
      let q := max 2 (max p₁ p₂)
      (∀ ε : ℝ, 0 ≤ ε → ε ≤ 2 →
        modulusOfConvexity m n p₁ p₂ ε ≤ (ε / 2) ^ p₁ ∧
        modulusOfConvexity m n p₁ p₂ ε ≤ (ε / 2) ^ p₂) ∧
      (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        modulusOfConvexity m n p₁ p₂ ε ≤ C₂ * ε ^ 2) ∧
      (∀ r : ℝ, r < q → ∀ c : ℝ, 0 < c →
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ 2 ∧ modulusOfConvexity m n p₁ p₂ ε < c * ε ^ r))

def H4 : Prop := (∀ (m n : ℕ), 2 ≤ m → 1 ≤ n → ∀ p₂ : ℝ, 1 ≤ p₂ →
      ∀ ε : ℝ, 0 < ε → ε ≤ 2 → modulusOfConvexity m n 1 p₂ ε = 0) ∧ (∀ (m n : ℕ), 1 ≤ m → 2 ≤ n → ∀ p₁ : ℝ, 1 ≤ p₁ →
      ∀ ε : ℝ, 0 < ε → ε ≤ 2 → modulusOfConvexity m n p₁ 1 ε = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_201816.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_201816_R1
