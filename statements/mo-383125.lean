import Mathlib

/-!
# MathOverflow 383125: Probability measure on R^n with given marginals and given correlation matrix

Source: https://mathoverflow.net/questions/383125
Credit: @YevhenDiachenko0

For a probability measure `λ` on `ℝ` with finite second moment, `P_{n,λ}` is the set of
probability measures on `ℝ^n` all of whose one-dimensional marginals are `λ`, and `c_n` sends
such a measure to its correlation matrix. The post has two yes/no questions (its first part,
"which `λ` make `c_n` onto", is open-ended and is not formalized):

* `λ = N(0,1)` makes `c_n` onto the `n × n` correlation matrices for every `n`; "what I am really
  asking here is if there are non Gaussian probabilities that satisfy such a condition".
* For such a `λ` and a stationary autocovariance `γ`, choose for every tuple of times
  `(t_1, ..., t_n)` some `μ_t ∈ P_{n,λ}` with correlation matrix `γ(t_i - t_j) / γ(0)`. Are these
  choices necessarily consistent in the sense of Kolmogorov's extension theorem?

`main` settles both with one `λ`: such a non-Gaussian `λ` exists (yes), and for it there is an
autocovariance `γ` for which the choices are not necessarily consistent (no).

Conventions: `ℝ^n` is `EuclideanSpace ℝ (Fin n)`; finite second moment is integrability of `x ^ 2`;
non-Gaussian means different from every `gaussianReal m v` (Dirac masses are the case `v = 0`);
a correlation matrix is a positive semidefinite real matrix with unit diagonal; the correlation
of coordinates `i, j` is `cov / (√Var_i * √Var_j)` (real division; a zero variance could not give
the diagonal value 1). Tuples of times are tuples of distinct integers (injective `t`), an
autocovariance is a `γ : ℤ → ℝ` with `γ 0 > 0` whose matrices `(γ (t i - t j))` are positive
semidefinite, and of Kolmogorov's consistency conditions only the projection one is used:
the image of `F (n+1) t` under dropping the last coordinate is `F n` of the truncated tuple
(the statement denies that this always holds, which is the stronger refutation).
-/

namespace OMA.S_mo_383125

open MeasureTheory ProbabilityTheory

/-- `mu` is a probability measure on `ℝ^n` all of whose one-dimensional marginals are `lam`
and whose correlation matrix is `C`. -/
def HasMarginalsCorr (lam : Measure ℝ) {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (mu : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsProbabilityMeasure mu ∧ (∀ i, mu.map (fun x => x i) = lam) ∧
    ∀ i j, cov[fun x => x i, fun x => x j; mu]
      / (√(Var[fun x => x i; mu]) * √(Var[fun x => x j; mu])) = C i j

theorem main : ∃ lam : Measure ℝ, IsProbabilityMeasure lam ∧
    Integrable (fun x : ℝ => x ^ 2) lam ∧
    (∀ (m : ℝ) (v : NNReal), lam ≠ gaussianReal m v) ∧
    (∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ), C.PosSemidef → (∀ i, C i i = 1) →
      ∃ mu, HasMarginalsCorr lam C mu) ∧
    ∃ γ : ℤ → ℝ, 0 < γ 0 ∧
      (∀ (n : ℕ) (t : Fin n → ℤ), Function.Injective t →
        (Matrix.of fun i j => γ (t i - t j)).PosSemidef) ∧
      ¬ ∀ F : (n : ℕ) → (Fin n → ℤ) → Measure (EuclideanSpace ℝ (Fin n)),
        (∀ (n : ℕ) (t : Fin n → ℤ), Function.Injective t →
          HasMarginalsCorr lam (Matrix.of fun i j => γ (t i - t j) / γ 0) (F n t)) →
        ∀ (n : ℕ) (t : Fin (n + 1) → ℤ), Function.Injective t →
          (F (n + 1) t).map (fun x : EuclideanSpace ℝ (Fin (n + 1)) =>
              (WithLp.toLp 2 (fun i : Fin n => x (Fin.castSucc i)) : EuclideanSpace ℝ (Fin n)))
            = F n (fun i => t (Fin.castSucc i)) := by
  sorry

end OMA.S_mo_383125
