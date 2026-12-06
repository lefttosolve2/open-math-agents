import OMAStatements.S_mo_375555

-- Reduction mo-375555.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_375555_R1

open OMA.S_mo_375555

def H1 : Prop := (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
      Matrix.trace (A.transpose * A) =
        ∑ j : Fin n, ‖(WithLp.toLp 2 (fun i : Fin m => A i j) : EuclideanSpace ℝ (Fin m))‖ ^ 2)

def H2 : Prop := (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), 0 ≤ (A.transpose * A).det)

def H3 : Prop := (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (A.transpose * A).det = A.det ^ 2)

def H4 : Prop := (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), m < n → (A.transpose * A).det = 0) ∧ (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
      (Q : Matrix (Fin n) (Fin n) ℝ), Q * Q.transpose = 1 →
      Matrix.trace ((A * Q).transpose * (A * Q)) = Matrix.trace (A.transpose * A) ∧
      ((A * Q).transpose * (A * Q)).det = (A.transpose * A).det) ∧ (∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X)
      (m n : ℕ) (A : X → Matrix (Fin m) (Fin n) ℝ),
      0 ≤ ∫ x, ((A x).transpose * A x).det ∂μ) ∧ (∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X)
      (m n : ℕ) (A : X → Matrix (Fin m) (Fin n) ℝ),
      m < n → (∫ x, ((A x).transpose * A x).det ∂μ) = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_375555.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_375555_R1
