import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# General Lower Bound of the Refined Bessis–Moussa–Villani Conjecture

Formal statement for `physics/statements/refined-bmv-general-lower-bound.lean`.
Problem: https://lefttosolve.com/physics/p/refined-bmv-general-lower-bound
-/

open scoped BigOperators Matrix

namespace OMA.Physics.refined_bmv_general_lower_bound

/-- Ordered matrix product of length `L` placing `A` at positions `i ∈ S` and `B` at `i ∉ S`. -/
def wordMatrixProd {d L : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (S : Finset (Fin L)) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((List.finRange L).map (fun i ↦ if i ∈ S then A else B)).prod

/-- Normalized average `𝒜_{n,m}(A, B) = (n+m choose n)⁻¹ ∑_{|S| = n} Re Tr(W_S(A, B))` over all
distinct formal words with `n` copies of `A` and `m` copies of `B`. -/
noncomputable def bmvWordAverage {d : ℕ} (n m : ℕ)
    (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ((Nat.choose (n + m) n : ℝ))⁻¹ *
    ∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard n,
      (Matrix.trace (wordMatrixProd A B S)).re

/-- General lower bound of Hägele's refined Bessis–Moussa–Villani conjecture:
for all positive integers `d, n, m ≥ 1` and all Hermitian matrices `H, K ∈ M_d(ℂ)`,
`Tr(exp(n H + m K)) ≤ 𝒜_{n,m}(exp H, exp K)`. -/
theorem main :
    ∀ (d n m : ℕ),
      1 ≤ d → 1 ≤ n → 1 ≤ m →
      ∀ (H K : Matrix (Fin d) (Fin d) ℂ),
        H.IsHermitian → K.IsHermitian →
        (Matrix.trace (NormedSpace.exp (n • H + m • K))).re ≤
          bmvWordAverage n m (NormedSpace.exp H) (NormedSpace.exp K) := by
  sorry

end OMA.Physics.refined_bmv_general_lower_bound
