import Mathlib

/-!
# Periodic sub-star-semigroups of C*-algebras are inverse star-semigroups
Source: https://mathoverflow.net/questions/431022
The asker observes that every periodic sub-star-semigroup of the matrix algebra `M_n(C)` with
conjugate transpose is an inverse star-semigroup, and wonders whether this is a special case of a
known general (operator-theoretic) result.  The claim below is such a general result: for an
arbitrary unital C*-algebra `A` (which contains `M_n(C)` with the operator norm as a special case),
every subset `S` closed under multiplication and star, all of whose elements `a` satisfy
`a^(2m) = a^m` for some `m ≥ 1`, satisfies the two inverse star-semigroup identities
`x x* x = x` and `x x* y y* = y y* x x*`.
-/

namespace OMA.S_mo_431022

theorem main : ∀ (A : Type) [CStarAlgebra A] (S : Set A),
    (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → (∀ a ∈ S, star a ∈ S) →
    (∀ a ∈ S, ∃ m : ℕ, 1 ≤ m ∧ a ^ (2 * m) = a ^ m) →
    (∀ x ∈ S, x * star x * x = x) ∧
    (∀ x ∈ S, ∀ y ∈ S, x * star x * (y * star y) = y * star y * (x * star x)) := by
  sorry

end OMA.S_mo_431022
