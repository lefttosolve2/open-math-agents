import Mathlib

/-!
# An intermediate exponent in the Riesz criterion

Source: MathOverflow question 340060, https://mathoverflow.net/questions/340060

Marcel Riesz (Acta Math. 40, 1916) introduced the entire function
`R(x) = ∑_{n ≥ 1} (-1)ⁿ xⁿ / (ζ(2n) Γ(n))` and showed that the Riemann hypothesis is equivalent to
`R(x) = O(x^{1/4 + ε})` as `x → ∞` for every `ε > 0`. Unconditionally one has
`R(x) = O(x^{1/2 + ε})` (the post calls the exponent `1/2` the trivial bound). Question (1) of the
post asks whether some intermediate exponent can be achieved: is there a bound `R(x) = O(x^θ)` with
an exponent `θ < 1/2`, better than `x^{1/2}` but possibly weaker than `x^{1/4 + ε}`? Through the
Mellin transform `Γ(1 - s/2) / ζ(s) = ∫₀^∞ x^{-s/2-1} R(x) dx`, such a bound would give a zero-free
half-plane `Re s > 2θ` for the Riemann zeta function, and conversely a zero-free half-plane
`Re s > σ` with `σ < 1` gives such a bound; no such half-plane is known. `main` states the yes answer
to question (1). Questions (2) and (3) of the post ask for an equivalent property of the zeros and a
closed form, which are not yes-or-no questions and are not part of `main`.

Formalization. The sum is indexed by `n + 1` with `n : ℕ`, so the term for `n` is
`(-1)^(n+1) x^(n+1) / (ζ(2n+2) Γ(n+1))`. Here `ζ` is Mathlib's `riemannZeta`, which is real on
real arguments, so its real part is used, and `Γ` is `Real.Gamma`. The series converges absolutely
for every real `x`, since `ζ(2n+2) ≥ 1` and `Γ(n+1) = n!`. The bound is Mathlib's big-O at
`atTop` against `x ^ θ` (real power); any exponent `θ < 1/2` is allowed, and a bound with an
exponent below `1/4` would in particular give one in `[1/4, 1/2)`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_340060

noncomputable def rieszFunction (x : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) /
    ((riemannZeta (2 * ((n : ℂ) + 1))).re * Real.Gamma ((n : ℝ) + 1))

theorem main :
    ∃ θ : ℝ, θ < 1 / 2 ∧ Asymptotics.IsBigO Filter.atTop rieszFunction (fun x : ℝ => x ^ θ) := by
  sorry

end OMA.S_mo_340060
