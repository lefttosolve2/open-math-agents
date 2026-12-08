import Mathlib

/-!
# Non-finitely based varieties and pseudovarieties

Source: https://mathoverflow.net/questions/179007
Credit: @SirMacke

The variety of semigroups defined by
`B = {(x^p y^p)^2 = (y^p x^p)^2 : p prime}` is non-finitely based (Isbell, 1970).
Question: is the pseudovariety defined by `B` (the class of all finite semigroups
satisfying every identity of `B`) also non-finitely based?

We state the first (specific) question, with the expected answer "yes": there is no
finite set `E` of semigroup identities such that a finite semigroup satisfies `E`
exactly when it satisfies `B`. (The source's second question, about an arbitrary
infinite basis of a non-finitely based variety, is a separate generalization and is
not stated here.)

Conventions: an identity is a pair of words in the free semigroup over countably many
variables (indexed by `ℕ`); a semigroup `S` satisfies `u = v` if every substitution
of elements of `S` for the variables gives equal values. "Finitely based" for the
pseudovariety is read, as in the source, with respect to (ordinary) identities.
-/

namespace OMA.S_mo_179007

/-- A semigroup identity `u = v`, with variables indexed by `ℕ`. -/
abbrev Identity := FreeSemigroup ℕ × FreeSemigroup ℕ

/-- `S` satisfies the identity `e` if both sides agree under every substitution. -/
def Satisfies (S : Type) [Semigroup S] (e : Identity) : Prop :=
  ∀ f : ℕ → S, FreeSemigroup.lift f e.1 = FreeSemigroup.lift f e.2

/-- `S` satisfies every identity of the set `E`. -/
def SatisfiesAll (S : Type) [Semigroup S] (E : Set Identity) : Prop :=
  ∀ e ∈ E, Satisfies S e

/-- `spow w n = w ^ (n + 1)` in a semigroup (positive powers). -/
def spow {M : Type} [Semigroup M] (w : M) : ℕ → M
  | 0 => w
  | n + 1 => spow w n * w

/-- `x ^ p` for a positive exponent `p`. -/
def pw {M : Type} [Semigroup M] (w : M) (p : ℕ) : M := spow w (p - 1)

/-- Isbell's basis `B = {(x^p y^p)^2 = (y^p x^p)^2 : p prime}`, with `x`, `y` the
variables `0`, `1`. -/
def B : Set Identity :=
  {e | ∃ p : ℕ, p.Prime ∧
    e = (pw (pw (FreeSemigroup.of 0) p * pw (FreeSemigroup.of 1) p) 2,
         pw (pw (FreeSemigroup.of 1) p * pw (FreeSemigroup.of 0) p) 2)}

/-- The pseudovariety of finite semigroups defined by `B` is non-finitely based:
no finite set of identities defines it among finite semigroups. -/
theorem main :
    ¬ ∃ E : Set Identity, E.Finite ∧
      ∀ (S : Type) [Semigroup S] [Finite S], (SatisfiesAll S E ↔ SatisfiesAll S B) := by
  sorry

end OMA.S_mo_179007
