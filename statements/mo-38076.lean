import Mathlib

/-!
# Specialization of Galois groups in two parameters, and prime ideal factorization

Source: https://mathoverflow.net/questions/38076
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (MathOverflow 38076, 2010). This follows up MathOverflow 34521. That question used the
following result: if `f(t, x) ∈ ℚ[t, x]` has degree `n` in `x`, and a rational specialization
`t = t₀` gives a separable polynomial `g(x)` of the same degree, then the Galois group of `g`
over `ℚ` is a subgroup of the Galois group of `f` over `ℚ(t)`. Keith Conrad proved it with the
splitting of prime ideals in extensions of Dedekind domains. The asker asks two things.
1. Does the result still hold over function fields in more than one variable? That is, for
   `f(s, t, x) ∈ ℚ[s, t, x]`, is the Galois group over `ℚ(t)` of the specialization at a rational
   `s = s₀` a subgroup of the Galois group of `f` over `ℚ(s, t)`?
2. More generally, does unique factorization into prime ideals hold in any domain that is not a
   Dedekind domain?

The comments answer both. For 1, the asker notes that viewing `f` over the Dedekind domain
`ℚ(t)[s]` makes Conrad's argument go through, and Brian Conrad's SGA1 argument gives the same.
For 2, Keith Conrad notes that a domain other than a field in which every nonzero proper ideal
factors uniquely into prime ideals is a Dedekind domain.

`main` is the conjunction of these two answers.
* First conjunct: let `f ∈ ℚ[t][s][x]` and `s₀ ∈ ℚ`, and let `g ∈ ℚ[t][x]` be `f` with `s = s₀`.
  Assume `g` has the same degree in `x` as `f` and is separable over `ℚ(t)`, the hypotheses of the
  result in MathOverflow 34521. Then there is an injective group homomorphism from the Galois group
  of `g` over `ℚ(t)` to the Galois group of `f` over `ℚ(s, t)`.
* Second conjunct: every integral domain in which every nonzero ideal is, in exactly one way, a
  product of prime ideals is a Dedekind domain.

A disproof is a specialization satisfying those hypotheses whose Galois group does not embed, or a
domain with unique factorization of nonzero ideals into prime ideals that is not Dedekind.

Conventions:
* `f : Polynomial (Polynomial (Polynomial ℚ))` is a polynomial in `x` whose coefficients lie in
  `ℚ[t][s]`. The innermost variable is `t` and the middle one is `s`, so `ℚ[t][s][x] = ℚ[s, t, x]`.
* Specializing `s = s₀` maps each coefficient by `Polynomial.evalRingHom (Polynomial.C s₀)`,
  which evaluates the middle variable at the constant `s₀`, giving `g ∈ ℚ[t][x]`.
* `RatFunc ℚ` is `ℚ(t)`, and `RatFunc (RatFunc ℚ)` is `ℚ(t)(s) = ℚ(s, t)`. The coefficients of `f`
  are sent to `ℚ(s, t)` along `ℚ[t][s] → ℚ(t)[s] → ℚ(t)(s)`.
* `natDegree` of `f` and of `g` is the degree in `x`. Mapping `g` into `ℚ(t)[x]` does not change it.
* `Polynomial.Gal p` is the automorphism group of a splitting field of `p` over the base field.
  "Is a subgroup of" means there is an injective group homomorphism.
* In the second conjunct the hypothesis is stated for every nonzero ideal `I`. For `I = ⊤` the
  empty product is the only factorization, since prime ideals are proper. A product of primes that
  equals a nonzero `I` cannot contain the zero ideal. Mathlib counts fields as Dedekind domains, so
  no field is a counterexample, matching the exclusion of fields in the comment.
-/

namespace OMA.S_mo_38076

open Polynomial

universe u

theorem main :
    (∀ (f : Polynomial (Polynomial (Polynomial ℚ))) (s₀ : ℚ),
      (f.map (Polynomial.evalRingHom (Polynomial.C s₀))).natDegree = f.natDegree →
      ((f.map (Polynomial.evalRingHom (Polynomial.C s₀))).map
        (algebraMap (Polynomial ℚ) (RatFunc ℚ))).Separable →
      ∃ φ : ((f.map (Polynomial.evalRingHom (Polynomial.C s₀))).map
          (algebraMap (Polynomial ℚ) (RatFunc ℚ))).Gal →*
        (f.map ((algebraMap (Polynomial (RatFunc ℚ)) (RatFunc (RatFunc ℚ))).comp
          (Polynomial.mapRingHom (algebraMap (Polynomial ℚ) (RatFunc ℚ))))).Gal,
        Function.Injective φ) ∧
    (∀ (R : Type u) [CommRing R] [IsDomain R],
      (∀ I : Ideal R, I ≠ ⊥ →
        ∃! m : Multiset (Ideal R), (∀ P ∈ m, P.IsPrime) ∧ m.prod = I) →
      IsDedekindDomain R) := by
  sorry

end OMA.S_mo_38076
