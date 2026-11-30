import Mathlib

/-!
# Unexpected result related to open question whether $\sum x^{n^3}$ can satisfy an ADE

Source: https://mathoverflow.net/questions/252570
Listed on the desk as https://lefttosolve.com/p/mo-252570

The question recalls that, in Stanley's *Enumerative Combinatorics*, Vol. 2, it is an open
question whether the power series `∑ x^(n^3)` can satisfy an algebraic differential equation
(ADE), and that Stanley remarks a positive answer would lead to a "completely unexpected result
about representing integers as sum of cubes". The same question is Rubel's Problem 4 (Trans.
Amer. Math. Soc. 280 (1983)) for the exponent `p = 3`: for which `p` does `∑_{n ≥ 0} z^(n^p)`
satisfy an ADE? For `p = 2` it does (Jacobi's differential equation for theta functions).

Which part is stated. The asker's two explicit questions, (a) which unexpected result Stanley
means and (b) whether it concerns constructive representations as sums of cubes, ask how to read
a remark, not for a theorem; Stanley answered (a) in a comment (there is no nice theory of the
number of representations of `n` as a sum of `k` cubes, and an ADE would give a recurrence for
these numbers). The precise mathematical content of the page is the open problem itself, so
`main` states it, in the direction the source expects (a positive answer would be "completely
unexpected"): the series `f(x) = ∑_{n ≥ 0} x^(n^3) = 1 + x + x^8 + x^27 + ⋯` satisfies NO
algebraic differential equation. A proof settles the open question negatively; an explicit ADE
for `f` would refute `main` and settle it positively.

Reading of the coefficients. The body of the question writes `∑ b_n x^(n^3)` without saying what
`b_n` is. The title, Ofir Gorodetsky's comment (`f(x) = ∑_n x^(n^3)`) and Stanley's own comment
(the numbers of representations of `n` as a sum of `k` cubes, which are the coefficients of the
`k`-th power of `∑ x^(n^3)`) all mean `b_n = 1`, as does Rubel's problem; so all coefficients are
`1` here.

Conventions.
- `f` is a formal power series over `ℚ` (`PowerSeries ℚ`); its coefficient of `x^m` is `1` if
  `m` is the cube of a natural number and `0` otherwise. Since `n ↦ n^3` is injective on `ℕ`,
  this is exactly `∑_{n ≥ 0} x^(n^3)`; the term `n = 0` is the constant term `1`.
- Derivatives are Mathlib's formal derivative `PowerSeries.derivative` (`d⁄dX`); `f^(i)` is its
  `i`-th iterate. On the unit disc these agree with the derivatives of the analytic function.
- An ADE for `f` is a NONZERO polynomial `P(X, Y_0, …, Y_k)` with rational coefficients, for some
  `k ≥ 0`, with `P(x, f, f', …, f^(k)) = 0` in `ℚ⟦X⟧`. The variables of `P` are indexed by
  `Option (Fin (k + 1))`: `none` is `X`, and `some i` is `Y_i`. Taking coefficients in `ℚ` loses
  nothing: `f` has rational coefficients, so if a nonzero `P` over any field `K ⊇ ℚ` (such as `ℂ`)
  annihilates `f`, then writing `P = ∑ c_j P_j` with the `c_j ∈ K` linearly independent over `ℚ`
  and the `P_j` over `ℚ` gives `P_j(x, f, …) = 0` for every `j`, and some `P_j` is nonzero.
-/

namespace OMA.S_mo_252570

open PowerSeries

/-- The power series `∑_{n ≥ 0} x^(n^3) = 1 + x + x^8 + x^27 + ⋯` over `ℚ`: the coefficient of
`x^m` is `1` when `m` is the cube of a natural number and `0` otherwise. -/
noncomputable def cubeSeries : ℚ⟦X⟧ :=
  open Classical in
  PowerSeries.mk fun m => if ∃ n : ℕ, n ^ 3 = m then 1 else 0

/-- The power series `f` satisfies an algebraic differential equation over `ℚ`: for some `k`
there is a nonzero polynomial `P(X, Y_0, …, Y_k)` with rational coefficients such that
`P(x, f, f', …, f^(k)) = 0`. The variable `none` stands for `X` and `some i` for `Y_i`, which is
evaluated at the `i`-th formal derivative of `f`. -/
def SatisfiesADE (f : ℚ⟦X⟧) : Prop :=
  ∃ k : ℕ, ∃ P : MvPolynomial (Option (Fin (k + 1))) ℚ, P ≠ 0 ∧
    MvPolynomial.aeval
      (fun v : Option (Fin (k + 1)) =>
        Option.elim v (PowerSeries.X : ℚ⟦X⟧) fun i => (⇑(d⁄dX ℚ))^[(i : ℕ)] f) P = 0

/-- The power series `∑_{n ≥ 0} x^(n^3)` satisfies no algebraic differential equation. -/
theorem main : ¬ SatisfiesADE cubeSeries := by
  sorry

end OMA.S_mo_252570
