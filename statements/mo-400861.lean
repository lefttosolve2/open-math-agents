import Mathlib

/-!
# Do random asymmetric games have more complicated strategies than random symmetric games?

Source: https://mathoverflow.net/questions/400861
Credit: @nlhoahiep

Question, as the source states it: "Let $\Delta \subset \mathbb R^n$ be the locus of vectors whose
entries are nonnegative and sum to $1$. For $M$ an $n \times n$ matrix over $\mathbb R$, let
$x_M \in \Delta$ be the vector $x$ that maximizes $\min_{y \in \Delta} x^T M y$. (For generic $M$,
this vector will be unique.) Let $|\operatorname{supp}(x_M)|$ be the number of entries of $x_M$
are nonzero. Is the expectation of $|\operatorname{supp}(x_M)|$ for $M$ a random matrix with all
entries independent and identically distributed with the uniform distribution on $[-1,1]$, greater
than the expectation of $|\operatorname{supp}(x_M)|$ for $M$ a random skew-symmetric matrix with
all entries above the diagonal independent and identically distributed with the uniform
distribution on $[-1,1]$?"

Conventions:
* The probability simplex $\Delta \subset \mathbb R^n$ is Mathlib's `stdSimplex ℝ (Fin n)`.
* Payoff matrices have type `Matrix (Fin n) (Fin n) ℝ`, and $x^T M y$ is `dotProduct x (M.mulVec y)`.
* For `2 ≤ n`, `stdSimplex ℝ (Fin n)` is nonempty and compact and `y ↦ dotProduct x (M.mulVec y)`
  is continuous, so `sInf ((fun y => dotProduct x (M.mulVec y)) '' stdSimplex ℝ (Fin n))` equals
  the exact minimum $\min_{y \in \Delta} x^T M y$.
* `suppSize M` is the number of nonzero entries of the unique maximizer `x_M ∈ stdSimplex ℝ (Fin n)`
  of `guaranteedPayoff M`, cast to `ℝ`, and `0` on the measure-zero set of non-generic matrices
  where the maximizer is not unique (which does not change either expectation).
* The uniform distribution on `[-1, 1]` is `ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1)`.
  The asymmetric random matrix law is the product measure `Measure.pi` on `Fin n × Fin n → ℝ`,
  assembled into a matrix by `asymMatrix`. The skew-symmetric random matrix law is `Measure.pi` on
  the strictly upper-triangular coordinates `{p : Fin n × Fin n // p.1 < p.2} → ℝ`, assembled into
  a skew-symmetric matrix (`M j i = -M i j`, zero diagonal) by `skewMatrix`. Expectations are
  Bochner integrals (`MeasureTheory.integral`).
* We quantify over `n : ℕ` with `2 ≤ n`. For `n = 0`, $\Delta$ is empty; for `n = 1`, $\Delta$ is
  the singleton `{fun _ => 1}`, so $|\operatorname{supp}(x_M)| = 1$ identically for both ensembles
  and the two expectations are equal. The source begins its discussion at `n = 2`.

`main` states the positive answer.
-/

namespace OMA.S_mo_400861

open MeasureTheory

/-- The uniform probability distribution on `[-1, 1]`. -/
noncomputable def uniformIcc : Measure ℝ :=
  ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1)

/-- The product law of `n^2` independent `Uniform[-1, 1]` matrix entries. -/
noncomputable def asymMeasure (n : ℕ) : Measure (Fin n × Fin n → ℝ) :=
  Measure.pi fun _ => uniformIcc

/-- Assemble a vector of `n^2` entries into an `n × n` matrix. -/
def asymMatrix {n : ℕ} (v : Fin n × Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => v (i, j)

/-- The product law of the strictly upper-triangular `Uniform[-1, 1]` entries of a random
skew-symmetric `n × n` matrix. -/
noncomputable def skewMeasure (n : ℕ) : Measure ({p : Fin n × Fin n // p.1 < p.2} → ℝ) :=
  Measure.pi fun _ => uniformIcc

/-- Assemble strictly upper-triangular entries into an `n × n` skew-symmetric matrix. -/
def skewMatrix {n : ℕ} (v : {p : Fin n × Fin n // p.1 < p.2} → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if h : i < j then v ⟨(i, j), h⟩
    else if h' : j < i then -v ⟨(j, i), h'⟩
    else 0

/-- The guaranteed payoff `min_{y ∈ Δ} xᵀ M y` of a mixed strategy `x` against payoff matrix `M`. -/
noncomputable def guaranteedPayoff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  sInf ((fun y => dotProduct x (M.mulVec y)) '' stdSimplex ℝ (Fin n))

/-- The support size `|supp(x_M)|` of the unique minimax-optimal strategy `x_M ∈ Δ` for `M`
(as a real number), taking value `0` on the measure-zero set of matrices where the maximizer
is not unique. -/
noncomputable def suppSize {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  open Classical in
  if h : ∃! x, x ∈ stdSimplex ℝ (Fin n) ∧
      IsMaxOn (guaranteedPayoff M) (stdSimplex ℝ (Fin n)) x then
    ((Finset.univ.filter fun i => h.choose i ≠ 0).card : ℝ)
  else 0

/-- For every `n ≥ 2`, the expected support size of the optimal strategy in a random asymmetric
`n × n` matrix game with i.i.d. `Uniform[-1, 1]` entries is strictly greater than in a random
skew-symmetric `n × n` matrix game with i.i.d. `Uniform[-1, 1]` strictly upper-triangular
entries. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      (∫ v, suppSize (skewMatrix v) ∂skewMeasure n) <
        (∫ v, suppSize (asymMatrix v) ∂asymMeasure n) := by
  sorry

end OMA.S_mo_400861
