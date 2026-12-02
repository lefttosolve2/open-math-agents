import Mathlib

/-!
# MO 500583: sums of two conjugacy classes in matrices over a finite field

Source: https://mathoverflow.net/questions/500583
Credit: @mjkang-estrella

The question. Let `V = M_n(F_q)`. Let `X` be a conjugacy class in `V` whose characteristic
polynomial is irreducible of degree `n`, and let `Y` be a conjugacy class whose characteristic
polynomial is a linear factor times an irreducible factor of degree `n - 1` (for `n = 2`, two
distinct linear factors). For `z` in `V` put `N(z) = #{(x, y) in X x Y : x + y = z}`. For `z1`,
`z2` with `trace z1 = trace z2 = trace X + trace Y`, the counts need not be equal (as a comment
on the question shows); the question asks whether `N(z1)` and `N(z2)` are approximately equal.

Answer formalized here: no. Whenever `n` is invertible in `F_q`, there is always a matrix `z1`
with the right trace and `N(z1) = 0` (namely the scalar matrix with that trace), and a matrix
`z2` with the right trace and `N(z2)` at least the average value `|X| |Y| / q^(n^2 - 1)` of `N`
on the trace hyperplane; in particular `N(z2) >= 1`. Since `|X| = |GL_n(F_q)| / (q^n - 1)` and
`|Y| = |GL_n(F_q)| / ((q - 1)(q^(n-1) - 1))`, this average is of order `q^((n-1)^2)` (for
`n = 2` it is `(q^2 - 1)/q`). The scalar matrix `z1` is semisimple, so restricting to
semisimple `z1`, `z2` (as suggested in the comments) does not rescue the claim.

Already answered on MathOverflow: no; the question has no answer, only comments.

Translation choices.
* `F` is any finite field with `q = Fintype.card F` elements; matrices are indexed by `Fin n`
  with `2 <= n`, and we assume `(n : F) != 0` (the characteristic does not divide `n`), which is
  what makes a scalar matrix of the prescribed trace exist.
* `X` is the conjugacy class `conjClass x0` of a matrix `x0` (conjugation by invertible
  matrices) whose characteristic polynomial is irreducible; its degree is `n` automatically.
* `Y` is the conjugacy class of a matrix `y0` whose characteristic polynomial is
  `(T - lam) * g` with `g` irreducible and `g lam != 0`; the last condition is the requirement
  that the linear factors be distinct when `n = 2` and is automatic when `n >= 3`.
* `N x0 y0 z` is the number of pairs `(x, y)` with `x` in `X`, `y` in `Y` and `x + y = z`,
  counted with `Set.ncard` (all sets are finite here). `trace X` and `trace Y` are the traces of
  the representatives `x0` and `y0`.
-/

namespace OMA.S_mo_500583

open Polynomial

/-- The conjugacy class of a square matrix under conjugation by invertible matrices. -/
def conjClass {F : Type*} [Field F] {n : ℕ} (a : Matrix (Fin n) (Fin n) F) :
    Set (Matrix (Fin n) (Fin n) F) :=
  {x | ∃ P : (Matrix (Fin n) (Fin n) F)ˣ, x = P.val * a * P⁻¹.val}

/-- `N(z)`: the number of pairs `(x, y)` in `X x Y` with `x + y = z`. -/
noncomputable def N {F : Type*} [Field F] {n : ℕ} (x0 y0 z : Matrix (Fin n) (Fin n) F) : ℕ :=
  Set.ncard {p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F |
    p.1 ∈ conjClass x0 ∧ p.2 ∈ conjClass y0 ∧ p.1 + p.2 = z}

/-- `N(z1)` and `N(z2)` are not approximately equal: one can be `0` while the other is at least
the average `|X| |Y| / q^(n^2 - 1)` (and at least `1`). -/
theorem main :
    ∀ (F : Type) [Field F] [Fintype F] (n : ℕ), 2 ≤ n → (n : F) ≠ 0 →
    ∀ (x0 y0 : Matrix (Fin n) (Fin n) F), Irreducible x0.charpoly →
    ∀ (lam : F) (g : F[X]), y0.charpoly = (X - C lam) * g → Irreducible g → g.eval lam ≠ 0 →
    ∃ z1 z2 : Matrix (Fin n) (Fin n) F,
      z1.trace = x0.trace + y0.trace ∧ z2.trace = x0.trace + y0.trace ∧
      N x0 y0 z1 = 0 ∧ 1 ≤ N x0 y0 z2 ∧
      (conjClass x0).ncard * (conjClass y0).ncard ≤ Fintype.card F ^ (n ^ 2 - 1) * N x0 y0 z2 := by
  sorry

end OMA.S_mo_500583
