import Mathlib

/-!
# Eigenvalue decomposition of empirical covariance matrix when n < d

Source: https://mathoverflow.net/questions/495492
Credit: @bufoproover

Let `1 ≤ n < d`, let `C` be a real symmetric positive definite `d × d`
covariance matrix, and let `X₁, …, Xₙ` be independent samples with law
`N(0, C)`. The empirical covariance is `Ĉ = (1/n) ∑ᵢ Xᵢ Xᵢᵀ`, with no
sample-mean subtraction. Almost surely, `Ĉ = U V Uᵀ`, where the columns of
`U` are orthonormal eigenvectors for the top `n` eigenvalues and `V` is
diagonal with those positive eigenvalues. With `S = C^(1/2)` the positive
definite square root, set `M = (Uᵀ S U) V⁻¹ (Uᵀ S U)`. What bounds on the
expectation of the Euclidean operator norm of `M` hold for every `C`?

Rows are indexed by `Fin d` and sample columns by `Fin n`, so the source's
sample `Xᵢ` corresponds to column `i - 1`. The sample matrix is `X = S G`,
where `G` has the product law of independent real standard Gaussians.
On the full-column-rank event, let `H = (Xᵀ X)⁻¹`. Then `P = X H Xᵀ` is
the orthogonal projection onto the sample span, and `B = n X H² Xᵀ` is
the Moore–Penrose pseudoinverse of `Ĉ`. The matrix `P S B S P` is `U M Uᵀ`
and has the same Euclidean operator norm as `M`, without requiring a
choice of eigenvectors. The integrand is zero on the null event of rank
deficiency, using Mathlib's zero convention for the inverse of a singular
matrix. Expectation is the extended nonnegative integral.

The uniform upper-bound answer is negative: for every fixed `1 ≤ n < d`
and every finite nonnegative bound, some positive definite `C` has an
expected operator norm strictly larger than that bound.
-/

namespace OMA.S_mo_495492

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

noncomputable def expectedNorm {n d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℝ) : ENNReal :=
  let μ : Measure (Fin d → Fin n → ℝ) :=
    Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin n => gaussianReal 0 1))
  let S := CFC.sqrt C
  lintegral μ (fun G =>
    let X : Matrix (Fin d) (Fin n) ℝ := S * Matrix.of G
    let H : Matrix (Fin n) (Fin n) ℝ := (X.transpose * X)⁻¹
    let P : Matrix (Fin d) (Fin d) ℝ := X * H * X.transpose
    let B : Matrix (Fin d) (Fin d) ℝ := (n : ℝ) • (X * (H * H) * X.transpose)
    ENNReal.ofReal ‖P * S * B * S * P‖)

theorem main :
    ∀ (n d : ℕ), 0 < n → n < d →
      ∀ b : ENNReal, b < ⊤ →
        ∃ C : Matrix (Fin d) (Fin d) ℝ, C.PosDef ∧ b < expectedNorm (n := n) C := by
  sorry

end OMA.S_mo_495492
