import Mathlib

/-!
# Weak convergence of finite-volume marginals on a countable product

MathOverflow 353031 asks how finite-volume Gaussian laws converge to their
Kolmogorov extension. For an increasing exhaustion of the lattice, extend
each marginal by zero off its finite volume. The extended laws converge
weakly in the product topology. Gaussianity is unnecessary once the laws
are given as marginals of the same probability measure.
https://mathoverflow.net/questions/353031
-/

open Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_353031

def restrictCoords {ι : Type*} (s : Finset ι) (x : ι → ℝ) : s → ℝ :=
  fun i => x i

def extendByZero {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : s → ℝ) : ι → ℝ :=
  fun i => if h : i ∈ s then x ⟨i, h⟩ else 0

theorem main :
    ∀ {ι : Type} [Countable ι] [DecidableEq ι] (s : ℕ → Finset ι),
      Monotone s → (∀ i, ∃ n, i ∈ s n) →
      ∀ (μ : ProbabilityMeasure (ι → ℝ))
        (ν : (n : ℕ) → ProbabilityMeasure (s n → ℝ)),
        (∀ n, (μ : Measure (ι → ℝ)).map (restrictCoords (s n)) =
          (ν n : Measure (s n → ℝ))) →
        ∃ μs : ℕ → ProbabilityMeasure (ι → ℝ),
          (∀ n, (μs n : Measure (ι → ℝ)) =
            (ν n : Measure (s n → ℝ)).map (extendByZero (s n))) ∧
          Tendsto μs atTop (𝓝 μ) := by
  sorry

end OMA.S_mo_353031
