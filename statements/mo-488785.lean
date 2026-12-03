import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# Non-uniform random energy model with site weights

Source: https://mathoverflow.net/questions/488785

For arbitrary positive site weights, the theorem gives a deterministic test for every
finite limiting free energy. It uses a product of one-dimensional integrals against
the known Gaussian law. The product is the exact finite-size Laplace transform of
the partition function. Evaluate it at the Laplace parameter $e^{\beta a_N x}$.
For convergence in probability to $L$, the product must tend to one at every
$x < L$ and to zero at every $x > L$.

Rows are indexed by $N \in \mathbb{N}$ and have variance $N+1$, so all rows have
positive size parameter. The weights may vary arbitrarily with the row. Independence
is required within each row. The scale $a_N$ can be $N+1$, or any positive scale
tending to infinity, including the normalized weights' entropy when it diverges.
The exact transform holds at finite size for every nonnegative Laplace parameter,
regardless of the scale or entropy. The sign convention is $F=-\log Z/\beta$.
-/

namespace OMA.S_mo_488785

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

noncomputable def partition {Ω : Type*} {m : ℕ} (β : ℝ) (w : Fin m → ℝ)
    (E : Fin m → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, w i * Real.exp (-β * E i ω)

noncomputable def freeEnergy {Ω : Type*} {m : ℕ} (β : ℝ) (w : Fin m → ℝ)
    (E : Fin m → Ω → ℝ) (ω : Ω) : ℝ :=
  -Real.log (partition β w E ω) / β

noncomputable def gaussianProduct {m : ℕ} (N : ℕ) (β : ℝ) (w : Fin m → ℝ)
    (t : ℝ) : ℝ :=
  ∏ i, ∫ z : ℝ, Real.exp (-t * (w i * Real.exp (-β * z)))
    ∂(gaussianReal 0 (N + 1 : ℝ≥0))

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : ℕ → ℕ) (α β : ℝ) (w : (N : ℕ) → Fin (n N) → ℝ)
      (E : (N : ℕ) → Fin (n N) → Ω → ℝ),
      (∀ N, 0 < n N) →
      0 < α →
      Tendsto (fun N : ℕ => Real.log (n N : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 α) →
      0 < β →
      (∀ N i, 0 < w N i) →
      (∀ N i, Measurable (E N i)) →
      (∀ N, iIndepFun (E N) μ) →
      (∀ N i, μ.map (E N i) = gaussianReal 0 (N + 1 : ℝ≥0)) →
      (∀ (N : ℕ) (t : ℝ), 0 ≤ t →
        (∫ ω, Real.exp (-t * partition β (w N) (E N) ω) ∂μ) =
          gaussianProduct N β (w N) t) ∧
      (∀ (a : ℕ → ℝ), (∀ N, 0 < a N) → Tendsto a atTop atTop → ∀ L : ℝ,
        TendstoInMeasure μ
          (fun N ω => freeEnergy β (w N) (E N) ω / a N) atTop (fun _ => L) ↔
        (∀ x < L, Tendsto (fun N => gaussianProduct N β (w N)
          (Real.exp (β * a N * x))) atTop (𝓝 1)) ∧
        (∀ x > L, Tendsto (fun N => gaussianProduct N β (w N)
          (Real.exp (β * a N * x))) atTop (𝓝 0))) := by sorry

end OMA.S_mo_488785
