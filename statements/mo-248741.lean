import Mathlib

/-!
# Polynomials with coefficients of one sign: factors need not have the property
Question: let `S ⊆ ℤ[x]` be the set of polynomials whose coefficients are all `≥ 0` or all
`≤ 0`; `S` is closed under products. If `f ∈ S` and `f = g h` with `g, h ∈ ℤ[x]`, must `g, h ∈ S`?
The question answers "no" with the example `x^3 + 1 = (x + 1)(x^2 - x + 1)`.

Formalized here: exactly this stated counterexample: `x^3 + 1 ∈ S`, the factorization holds
in `ℤ[x]`, `x + 1 ∈ S`, and `x^2 - x + 1 ∉ S`. (The "extra restrictions on `f`" part of the
question is not formalized.)

Source: https://mathoverflow.net/questions/248741
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_248741

open Polynomial

/-- Polynomials all of whose coefficients are `≥ 0`, or all of whose coefficients are `≤ 0`. -/
def inS (p : ℤ[X]) : Prop := (∀ i, 0 ≤ p.coeff i) ∨ (∀ i, p.coeff i ≤ 0)

theorem main : inS (X ^ 3 + 1) ∧ (X ^ 3 + 1 : ℤ[X]) = (X + 1) * (X ^ 2 - X + 1) ∧
    inS (X + 1) ∧ ¬ inS (X ^ 2 - X + 1) := by sorry

end OMA.S_mo_248741
