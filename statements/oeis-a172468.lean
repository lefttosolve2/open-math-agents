import Mathlib

/-!
# A172468: Numbers such that A166986(n)/2 - A167389(n) = 1.

Source: https://oeis.org/A172468
Credit: @bufoproover

A172468 lists, in increasing order starting at index 1, the positive integers
`n` for which `A166986(n)/2 - A167389(n) = 1`. Its successive differences,
listed in A172470, are conjectured to be restricted to 9, 52, and 61.
Two qualifying integers are consecutive if no qualifying integer lies
strictly between them. ([oeis.org](https://oeis.org/A172468/internal))

For positive `n`, `A166986(n) = 2 * floor((n + 2)/log(2)) - 4`, where
`log` is the natural logarithm and `floor` is the integer floor.
For `A167389(n)`, let `u` be the value of the positive-index Lambert W
branch `n` at `-log(2)/2`: it satisfies `u * exp(u) = -log(2)/2` and
`Im(u) + arg(u) = (2*n + 1)*π`. With `w = u/log(2)`, the value of
`A167389(n)` is `(arg(exp(-w)) + Im(w))/(2*π)`. Here `exp` is the complex
exponential, `Im` is the imaginary part, and `arg` is the principal
argument in `(-π, π]`. The defining equality is taken in the reals. ([oeis.org](https://oeis.org/A166986/internal))

The source also notes that `61 - 52 = 9`, `(52 + 2)/9 = 6`,
`(61 + 2)/9 = 7`, `lcm(9, 52, 61) = 28548 = 13^4 - 13`, and `6 + 7 = 13`.
These identities are not additional conditions on the gaps. ([oeis.org](https://oeis.org/A172468/internal))
-/

namespace OMA.S_oeis_a172468

noncomputable def a166986 (n : ℕ) : ℤ :=
  2 * Int.floor (((n : ℝ) + 2) / Real.log 2) - 4

def IsLambertBranchValue (n : ℕ) (u : ℂ) : Prop :=
  u * Complex.exp u = Complex.ofReal (-(Real.log 2) / 2) ∧
    u.im + Complex.arg u = (2 * (n : ℝ) + 1) * Real.pi

noncomputable def a167389Value (u : ℂ) : ℝ :=
  let w := u / Complex.ofReal (Real.log 2)
  (Complex.arg (Complex.exp (-w)) + w.im) / (2 * Real.pi)

def IsA172468Term (n : ℕ) : Prop :=
  0 < n ∧ ∃ u : ℂ, IsLambertBranchValue n u ∧
    (a166986 n : ℝ) / 2 - a167389Value u = 1

theorem main :
    ∀ m n : ℕ, m < n → IsA172468Term m → IsA172468Term n →
      (∀ k : ℕ, m < k → k < n → ¬ IsA172468Term k) →
      n - m = 9 ∨ n - m = 52 ∨ n - m = 61 := by
  sorry

end OMA.S_oeis_a172468
