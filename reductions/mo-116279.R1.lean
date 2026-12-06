import OMAStatements.S_mo_116279

-- Reduction mo-116279.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_116279_R1

open OMA.S_mo_116279

def H1 : Prop := ∀ (k d : ℕ), 0 < k → k < d →
      (∀ᵐ x ∂matrixLaw k d, (Matrix.of x * (Matrix.of x).transpose).det ≠ 0)

def H2 : Prop := ∀ (k d : ℕ), ∀ (i : Fin d) (j : Fin k),
        Measurable (pseudoEntry i j)

def H3 : Prop := ∀ (k d : ℕ), (∀ (m : ℝ) (v : ℝ≥0), (matrixLaw k d).map (pseudoEntry i j) ≠ gaussianReal m v)

def H4 : Prop := ∀ (k d : ℕ), Integrable (pseudoEntry i j) (matrixLaw k d) ∧ (∫ R, pseudoEntry i j R ∂matrixLaw k d) = 0 ∧ evariance (pseudoEntry i j) (matrixLaw k d) =
          if d = k + 1 then ⊤ else ENNReal.ofReal (1 / ((d : ℝ) * (d - k - 1)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_116279.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_116279_R1
