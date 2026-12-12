import Mathlib

/-!
# Klein–Nagata: a non-singular quadric in at least five variables gives a UFD

Source: https://mathoverflow.net/questions/403684
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (MathOverflow 403684, 2021). Let `k` be a field of characteristic other than `2`.
Klein and Nagata showed that `R := k[X₁, …, Xₙ] / (Q)` is a unique factorization domain whenever
`Q` is a non-singular quadratic form in the `X`'s and `n ≥ 5`. The question asks for a reference
for this result. The answer points to Theorem 8.2 of Samuel's TIFR lecture notes on unique
factorization domains and to Theorem 60.12 of Scheja–Storch, Lehrbuch der Algebra II.

`main` states the theorem: for every field `k` with `2 ≠ 0`, every `n ≥ 5` and every non-singular
quadratic form `Q` over `k` in `n` variables, the quotient ring `k[X₁, …, Xₙ] / (Q)` is an
integral domain and a unique factorization monoid. A disproof is a field `k` of characteristic
other than `2`, some `n ≥ 5` and a non-singular quadratic form `Q` for which this quotient ring
is not a domain or not a UFD.

Conventions:
* The variables are `X i` for `i : Fin n`, so the polynomial ring is `MvPolynomial (Fin n) k`.
* Because `2 ≠ 0` in `k`, every quadratic form in `X₁, …, Xₙ` is
  `Q = ∑ᵢ ∑ⱼ Aᵢⱼ Xᵢ Xⱼ` for exactly one symmetric matrix `A`, and `Q` is non-singular exactly
  when `det A ≠ 0`. So quantifying over symmetric `A` with `det A ≠ 0` covers every non-singular
  form exactly once.
* `UniqueFactorizationMonoid` is only defined for a cancellative commutative monoid with zero, so
  the conclusion first supplies an `IsDomain` instance for the quotient ring and then asserts
  `UniqueFactorizationMonoid` for it. Together they say the ring is a UFD.
-/

namespace OMA.S_mo_403684

open MvPolynomial

universe u

theorem main :
    ∀ (k : Type u) [Field k], (2 : k) ≠ 0 →
      ∀ (n : ℕ), 5 ≤ n →
      ∀ A : Matrix (Fin n) (Fin n) k, A.IsSymm → A.det ≠ 0 →
        ∃ _ : IsDomain (MvPolynomial (Fin n) k ⧸
            Ideal.span {∑ i : Fin n, ∑ j : Fin n, C (A i j) * X i * X j}),
          UniqueFactorizationMonoid (MvPolynomial (Fin n) k ⧸
            Ideal.span {∑ i : Fin n, ∑ j : Fin n, C (A i j) * X i * X j}) := by
  sorry

end OMA.S_mo_403684
