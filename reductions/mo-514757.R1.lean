import OMAStatements.S_mo_514757

-- Reduction mo-514757.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_514757_R1

open OMA.S_mo_514757

def H1 : Prop := ∀ (n : ℕ), 0 < n → ∀ (ε : ℝ), 0 < ε →
      (∀ x : Fin n → ℝ, inCube x →
        0 < shrink ε x ∧ shrink ε x < 1 ∧
        sameCell ε x (interiorStart ε x) ∧
        ∃ r : ℝ, 0 < r ∧ ∀ y : Fin n → ℝ, (∀ i, |y i - interiorStart ε x i| < r) →
          sameCell ε x y)

def H2 : Prop := ∀ (n : ℕ), (∀ v : Fin n → ℝ, (∀ i, v i ≠ 0) →
        (nontrivialChord ε v ↔ uniformSigns (directionSigns v)))

def H3 : Prop := ∀ (n : ℕ), successProbability n = 2 / (2 : ℝ) ^ n

def H4 : Prop := ∀ (n : ℕ), expectedAttempts n = (2 : ℝ) ^ (n - 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_514757.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_514757_R1
