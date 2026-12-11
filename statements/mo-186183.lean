import Mathlib

/-!
# When is the ratio of Jacobi theta functions algebraic?

Source: https://mathoverflow.net/questions/186183
Credit: @zhoubobby

With the Jacobi theta functions in nome form (MathWorld (31), (32))
`θ₂(q) = 2 q^{1/4} ∑_{k ≥ 0} q^{k(k+1)}` and `θ₃(q) = 1 + 2 ∑_{k ≥ 1} q^{k²}`,
the question defines, for natural `n`, `f(n) = θ₂(-e^{-π√n}) / θ₃(-e^{-π√n})`, reports that `f(n)`
is numerically algebraic for a list of `n` that "might be incomplete", and asks when `f(n)` is
algebraic and whether it is algebraic for other `n` (Q1, Q4).

`main` states the affirmative answer to Q4 in its strongest form: `f(n)` is algebraic over `ℚ`
for every natural `n ≥ 1`. Q2 (why Heegner numbers appear) and Q3 (closed forms) are not precise
claims and are omitted.

Conventions:
* `n ≥ 1`: for `n = 0` the nome is `-1` and the series diverge, so `f(0)` is undefined.
* The nome `q = -e^{-π√n}` is negative, so `q^{1/4}` is taken in `ℂ` with the principal branch
  (`Complex.cpow`). Another branch multiplies `f(n)` by a fourth root of unity, which does not
  change whether `f(n)` is algebraic.
* The series are `tsum`s over `ℕ`; they converge absolutely since `|q| < 1`.
-/

namespace OMA.S_mo_186183

open Complex

/-- `θ₂(q) = 2 q^{1/4} ∑_{k ≥ 0} q^{k(k+1)}` (MathWorld (31)), principal branch of `q^{1/4}`. -/
noncomputable def theta2 (q : ℂ) : ℂ :=
  2 * q ^ ((1 : ℂ) / 4) * ∑' k : ℕ, q ^ (k * (k + 1))

/-- `θ₃(q) = 1 + 2 ∑_{k ≥ 1} q^{k²}` (MathWorld (32)). -/
noncomputable def theta3 (q : ℂ) : ℂ :=
  1 + 2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2)

/-- The nome `-e^{-π√n}`. -/
noncomputable def nome (n : ℕ) : ℂ :=
  ((-Real.exp (-Real.pi * Real.sqrt n) : ℝ) : ℂ)

/-- `f(n) = θ₂(-e^{-π√n}) / θ₃(-e^{-π√n})`. -/
noncomputable def f (n : ℕ) : ℂ :=
  theta2 (nome n) / theta3 (nome n)

theorem main : ∀ n : ℕ, 1 ≤ n → IsAlgebraic ℚ (f n) := by
  sorry

end OMA.S_mo_186183
