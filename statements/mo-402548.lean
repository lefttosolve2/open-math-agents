import Mathlib

/-!
# intersection of two height 2 primes must contain a non-zero prime?

Source: https://mathoverflow.net/questions/402548
Credit: ＠StanislavHronek94
Problem by user 1 (MathOverflow; CC BY-SA 4.0), quoting a question of Kaplansky.

The question: the post quotes *"Kaplansky asked if in a Noetherian domain the intersection of two
height 2 primes must contain a non-zero prime."* and asks for its motivation and a reference.
The requests for motivation and a reference are not mathematical statements; this file states
the affirmative answer to the quoted yes/no question.

Conventions: a Noetherian domain is a commutative ring `R : Type` with `[IsDomain R]` and
`[IsNoetherianRing R]`. *Height* is Mathlib's `Ideal.height` (Krull height, in `ℕ∞`). *Two*
primes is read as two distinct prime ideals `P ≠ Q` (for `P = Q` the conclusion holds anyway,
because a height 2 prime contains a height 1 prime). *Contain a non-zero prime* means: there is a
prime ideal `p ≠ ⊥` with `p ≤ P ⊓ Q` (`P ⊓ Q` is the intersection `P ∩ Q`).
-/

namespace OMA.S_mo_402548

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (P Q : Ideal R),
    P.IsPrime → Q.IsPrime → P ≠ Q → P.height = 2 → Q.height = 2 →
    ∃ p : Ideal R, p.IsPrime ∧ p ≠ ⊥ ∧ p ≤ P ⊓ Q := by
  sorry

end OMA.S_mo_402548
