import Mathlib

/-!
# Positive definite random matrices from a factor decomposition

R Hahn's factor construction in https://mathoverflow.net/a/69500 answers
the request for alternatives to a dimension-normalized Wishart distribution
in https://mathoverflow.net/questions/69495.

In every positive dimension, a Gram matrix plus a positive diagonal matrix
is positive definite. The diagonal means add, and independent diagonal
noise contributes its full variance without any dimension-dependent scaling.
-/

open Matrix MeasureTheory ProbabilityTheory

namespace OMA.S_mo_69495

def factorDraw {p k : ℕ} (B : Matrix (Fin p) (Fin k) ℝ) (d : Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  B * Bᵀ + diagonal d

theorem main : ∀ (p k : ℕ), 0 < p → k ≤ p →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : Ω → Matrix (Fin p) (Fin k) ℝ) (d : Ω → Fin p → ℝ),
      (∀ ω i, 0 < d ω i) →
      (∀ ω, (factorDraw (B ω) (d ω)).PosDef) ∧
      ∀ i : Fin p,
        let X := fun ω => (B ω * (B ω)ᵀ) i i
        let Y := fun ω => d ω i
        let S := fun ω => factorDraw (B ω) (d ω) i i
        MemLp X 2 μ → MemLp Y 2 μ → IndepFun X Y μ →
        (∫ ω, S ω ∂μ) = (∫ ω, X ω ∂μ) + (∫ ω, Y ω ∂μ) ∧
        variance S μ = variance X μ + variance Y μ := by
  sorry

end OMA.S_mo_69495
