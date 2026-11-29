import Mathlib

/-!
# From pointwise to uniform lower bounds for continuous selections of a semialgebraic set

Source: https://mathoverflow.net/questions/285526

Question (MathOverflow 285526). Let `M ⊆ [0,1] × ℝ^n` be a compact semialgebraic set and
`δ₀ > 0`. Suppose that for every finite collection `t_1, …, t_K ∈ [0,1]` there is a continuous
function `x : [0,1] → ℝ^n` whose graph lies in `M` and with `‖x(t_k)‖ ≥ δ₀` for every `k`. Does it
follow that there is a continuous `x : [0,1] → ℝ^n` whose graph lies in `M` and with
`‖x(t)‖ ≥ δ₀` for every `t ∈ [0,1]`?

`main` states the answer: no.

Conventions:
* Points of `[0,1] × ℝ^n` are pairs `(t, x)` with `x : EuclideanSpace ℝ (Fin n)` (Euclidean norm).
* A polynomial `p` in the `n + 1` variables `t, x_0, …, x_{n-1}` (indexed by `Fin (n + 1)`, the
  variable `0` being `t`) is evaluated at `(t, x)` through `Fin.cons t x`.
* A set is semialgebraic when it is a finite union of basic sets, each defined by finitely many
  polynomial equations `p = 0`, strict inequalities `q > 0` and weak inequalities `r ≥ 0`.
* A function `x` on `[0,1]` is given as `x : ℝ → EuclideanSpace ℝ (Fin n)` continuous on
  `Set.Icc 0 1`; its graph lies in `M` when `(t, x t) ∈ M` for all `t ∈ [0,1]`.
-/

namespace OMA.S_mo_285526

/-- Evaluation of a polynomial in the variables `t, x_0, …, x_{n-1}` at the point `(t, x)`. -/
noncomputable def evalAt {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval (Fin.cons z.1 fun i => z.2 i) p

/-- `M` is semialgebraic: a finite union of sets cut out by polynomial equations, strict
inequalities and weak inequalities. -/
def IsSemialgebraic {n : ℕ} (M : Set (ℝ × EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (k : ℕ) (E G H : Fin k → Finset (MvPolynomial (Fin (n + 1)) ℝ)),
    M = ⋃ i, {z | (∀ p ∈ E i, evalAt p z = 0) ∧ (∀ q ∈ G i, 0 < evalAt q z) ∧
      (∀ r ∈ H i, 0 ≤ evalAt r z)}

/-- A continuous function on `[0,1]` whose graph lies in `M` and whose norm is at least `δ₀` at
every point of `S`. -/
def GoodSelection {n : ℕ} (M : Set (ℝ × EuclideanSpace ℝ (Fin n))) (δ₀ : ℝ) (S : Set ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn x (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, (t, x t) ∈ M) ∧ ∀ t ∈ S, δ₀ ≤ ‖x t‖

/-- The finite version of the property does not imply the uniform version. -/
theorem main :
    ¬ ∀ (n : ℕ) (M : Set (ℝ × EuclideanSpace ℝ (Fin n))) (δ₀ : ℝ),
      M ⊆ Set.Icc 0 1 ×ˢ Set.univ → IsCompact M → IsSemialgebraic M → 0 < δ₀ →
      (∀ T : Finset ℝ, (↑T : Set ℝ) ⊆ Set.Icc 0 1 → ∃ x, GoodSelection M δ₀ ↑T x) →
      ∃ x, GoodSelection M δ₀ (Set.Icc 0 1) x := by
  sorry

end OMA.S_mo_285526
