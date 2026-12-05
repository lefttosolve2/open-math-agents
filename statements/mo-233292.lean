import Mathlib

/-!
# A unit that is `1` modulo an unramified prime `π` of a cyclic cubic field but not modulo `π²`

Source: https://mathoverflow.net/questions/233292
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (MathOverflow 233292, 2016). Let `K/ℚ` be a cubic Galois extension with class number `1`,
so `Gal(K/ℚ)` is cyclic of order `3` and `𝓞_K` is a principal ideal domain. Let `p` be a rational
prime that does not divide `disc(K)`, so `p` splits completely or is inert in `K`. Let `π` be a
prime of `𝓞_K` above `p`. Does the unit group `𝓞_K^×` contain a unit `ε` with `(π) ∣ (ε - 1)`
but `(π²) ∤ (ε - 1)`?

`main` states that the answer is yes for every such field `K`, every such prime `p` and every prime
element `π` of `𝓞_K` above `p`. A disproof is a cyclic cubic field `K` of class number `1`, a
prime `p` with `p ∤ disc(K)` and a prime element `π` of `𝓞_K` dividing `p` such that every unit
`ε` with `π ∣ ε - 1` also satisfies `π² ∣ ε - 1`.

Conventions:
* `K` is a number field with `Module.finrank ℚ K = 3` and `IsGalois ℚ K`. A group of order `3` is
  cyclic, so these are exactly the cyclic cubic fields.
* `NumberField.classNumber K = 1` is the class number hypothesis, `NumberField.discr K : ℤ` is the
  absolute discriminant of `K`, and `𝓞 K` is its ring of integers.
* The primes of `𝓞_K` above `p` are the prime ideals containing `p`. As `𝓞_K` is a principal ideal
  domain, they are exactly the ideals `(π)` for prime elements `π` with `π ∣ p`, and the
  condition `p ∤ disc(K)` makes them unramified.
* For elements of `𝓞 K`, `π ∣ x` is the same as the ideal divisibility `(π) ∣ (x)` used in the
  question.
-/

namespace OMA.S_mo_233292

open NumberField

universe u

theorem main :
    ∀ (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K],
      Module.finrank ℚ K = 3 → classNumber K = 1 →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ discr K →
      ∀ π : 𝓞 K, Prime π → π ∣ (p : 𝓞 K) →
        ∃ ε : (𝓞 K)ˣ, π ∣ (ε : 𝓞 K) - 1 ∧ ¬ π ^ 2 ∣ (ε : 𝓞 K) - 1 := by
  sorry

end OMA.S_mo_233292
