import Mathlib

/-!
# An R-recursion and the sequence A249833
The question defines A249833 by the exponential generating function equation
A(x) = 1 + int A(x) + A(x)^2 log A(x) dx, with initial terms
1, 1, 2, 7, 34, 210, 1574, 13866, 140340, 1604284, 20439484, 287152488, 4409695952, 73482586464,
and a two-variable recursion R(n, q) = R(n-1, q+1) + (q+1) sum_{j=0}^{q} binom(q, j) R(n-1, j),
R(0, q) = 1, with the conjecture R(n-1, 0) = a(n) for n > 0.

This file formalizes only the finite special case: R(n-1, 0) equals a(n), where a(0), a(1), ... are the exponential generating function coefficients, i.e. the (n+1)-th listed
term of the sequence for n = 1, ..., 13 (the recursion R is defined here exactly as in
the question; the terms are the ones printed in the question). The general
conjecture and the generating function equation are not formalized.

Source: https://mathoverflow.net/questions/460960

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_460960

/-- The recursion `R(n, q) = R(n-1, q+1) + (q+1) * ∑_{j=0}^{q} C(q, j) R(n-1, j)`, `R(0, q) = 1`. -/
def R : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, q => R n (q + 1) + (q + 1) * ∑ j ∈ Finset.range (q + 1), Nat.choose q j * R n j

theorem main : ∀ n ∈ Finset.Icc 1 13,
    R (n - 1) 0 = [1, 1, 2, 7, 34, 210, 1574, 13866, 140340, 1604284, 20439484, 287152488, 4409695952, 73482586464].getD n 0 := by sorry

end OMA.S_mo_460960
