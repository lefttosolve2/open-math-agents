import Mathlib

/-!
# When does an infinite product of random matrices have finite expected norm?

Source: https://mathoverflow.net/questions/369125
Reference: A. Defossez and F. Bach, Averaged Least-Mean-Squares: Bias-Variance Trade-offs
and Optimal Sampling Distributions (AISTATS 2015), Lemma 1.
Credit: @zebramaster

Given a finite nonempty family of vectors `x : Fin m → Fin d → ℝ` and a positive scalar `a > 0`,
set `A i = I - a * (x i) (x i)ᵀ` and sample `n` indices uniformly with replacement from `Fin m`.
Let `expectedNormSq x a n = E[‖A_{i_1} ... A_{i_n}‖_F^2]` be the expected squared Frobenius norm
of the random product of length `n`.

In Defossez-Bach Lemma 1, the stability condition on symmetric matrices `M ∈ S(ℝ^d)` is
`2 * Tr(M * X^2 * M) ≥ a * E[(xᵀ M x)^2]` (strictly `>` for contraction to `0`), where
`X^2 = (1 / m) ∑ i, (x i)(x i)ᵀ` is the second-moment matrix and
`E[(xᵀ M x)^2] = (1 / m) ∑ i, (∑ j k, M j k * x i j * x i k)^2` is the fourth-moment quadratic
form `M_{jk} X^4_{jklr} M_{lr}` (note: the MathOverflow post asks whether this condition from
Defossez-Bach Lemma 1 is both sufficient and necessary; for `d = 1` it reduces to
`a * E[x^4] ≤ 2 * E[x^2]`).

We state both full-generality equivalences:
1. `expectedNormSq x a n` converges to a finite limit as `n → ∞` iff the non-strict
   Defossez-Bach inequality holds for all real symmetric `d × d` matrices `M`.
2. `expectedNormSq x a n` converges to `0` as `n → ∞` iff the strict Defossez-Bach
   inequality holds for all nonzero real symmetric `d × d` matrices `M`.
-/

namespace OMA.S_mo_369125

noncomputable section
open Finset Matrix
open scoped BigOperators

/-- The rank-one update matrix `I - a * v vᵀ`. -/
def stepMatrix {d : ℕ} (a : ℝ) (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - a • Matrix.of fun i j => v i * v j

/-- Product `A_{idx 0} * ... * A_{idx (n - 1)}` of `n` matrices drawn from `{stepMatrix a (x i)}`. -/
def prodMatrix {d m : ℕ} (x : Fin m → Fin d → ℝ) (a : ℝ) :
    (n : ℕ) → (Fin n → Fin m) → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 1
  | n + 1, idx =>
      stepMatrix a (x (idx 0)) * prodMatrix x a n (fun k => idx k.succ)

/-- Squared Frobenius norm `‖M‖_F^2 = ∑ i j, (M i j)^2`. -/
def frobNormSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2

/-- Expected squared Frobenius norm `E[‖A_1 ... A_n‖_F^2]` under uniform i.i.d. sampling. -/
def expectedNormSq {d m : ℕ} (x : Fin m → Fin d → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  (∑ idx : Fin n → Fin m, frobNormSq (prodMatrix x a n idx)) / (m : ℝ) ^ n

/-- Second-moment matrix `X^2 = (1 / m) ∑ i, (x i)(x i)ᵀ`. -/
def secondMoment {d m : ℕ} (x : Fin m → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / (m : ℝ)) • ∑ i : Fin m, Matrix.of fun j k => x i j * x i k

/-- Fourth-moment quadratic form `E[(xᵀ M x)^2] = M_{jk} X^4_{jklr} M_{lr}`. -/
def fourthMomentQuad {d m : ℕ} (x : Fin m → Fin d → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∑ i : Fin m, (∑ j : Fin d, ∑ k : Fin d, M j k * x i j * x i k) ^ 2) / (m : ℝ)

theorem main :
    ∀ (d m : ℕ), 0 < m → ∀ (x : Fin m → Fin d → ℝ) (a : ℝ), 0 < a →
      ((∃ L : ℝ, Filter.Tendsto (expectedNormSq x a) Filter.atTop (nhds L)) ↔
        ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm →
          a * fourthMomentQuad x M ≤ 2 * (M * secondMoment x * M).trace) ∧
      (Filter.Tendsto (expectedNormSq x a) Filter.atTop (nhds 0) ↔
        ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm → M ≠ 0 →
          a * fourthMomentQuad x M < 2 * (M * secondMoment x * M).trace) := by
  sorry

end

end OMA.S_mo_369125
