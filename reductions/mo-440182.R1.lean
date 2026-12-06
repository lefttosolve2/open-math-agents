import OMAStatements.S_mo_440182

-- Reduction mo-440182.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_440182_R1

open OMA.S_mo_440182

def H1 : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), Convex ℝ (logFeasible A)

def H2 : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (∀ u : (Fin n ⊕ Fin n) → ℝ, (∏ i, Real.exp (u i)) = Real.exp (∑ i, u i))

def H3 : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (∀ d : (Fin n ⊕ Fin n) → ℝ,
      (∀ i : Fin n, ∃ j, A i j ≠ 0) →
      (∀ j : Fin n, ∃ i, A i j ≠ 0) →
      (block A + Matrix.diagonal d).PosSemidef →
      ∃ u ∈ logFeasible A, ∀ i, Real.exp (u i) = d i)

def H4 : Prop := ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (((∃ i : Fin n, ∀ j, A i j = 0) ∨ (∃ j : Fin n, ∀ i, A i j = 0)) →
      ∃ d : (Fin n ⊕ Fin n) → ℝ, (block A + Matrix.diagonal d).PosSemidef ∧
        (∏ i, d i) = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_440182.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_440182_R1
