import Mathlib

/-!
# Embedding a given affine variety as a divisor

Source: https://mathoverflow.net/questions/306718 (posed by Lisa S.; tagged ag.algebraic-geometry,
ac.commutative-algebra; no answers when this statement was written).
Listed on the desk as https://lefttosolve.com/p/mo-306718

The question, as the source states it (including its final edit):

  Let `A` be a finite type algebra over `ℂ`. Does there exist a finite type `ℂ`-algebra `B` and a
  nonzero divisor `b ∈ B` such that `B / b ≅ A` and `B[1/b]` is Cohen-Macaulay (or, even better,
  regular)? EDIT: In the view of the very helpful counterexample of Jason Starr given in the
  comments below, let us assume in addition that `A` is (S₂).

What is stated. `main` states the question in its final form: for every finitely generated
`ℂ`-algebra `A` that satisfies (S₂), there are a finitely generated `ℂ`-algebra `B`, a nonzero
divisor `b ∈ B` with `B / bB ≃ₐ[ℂ] A`, and `B[1/b]` Cohen-Macaulay. The parenthetical "or, even
better, regular" is a strengthening that the source offers as a bonus; it is not stated here, and
Cohen-Macaulay is the property the question asks for. The (S₂) hypothesis is included because the
edit adds it: without it, a comment by Jason Starr on the source gives a counterexample
(`A = ℂ[s,t,u]/⟨st, su⟩`, which is not (S₂)). The remaining comments treat special cases (`A` a
complete intersection, or Cohen-Macaulay of codimension 2) and the rigidity of isolated quotient
singularities, which bears on the "regular" variant; none settles the question for all (S₂)
algebras `A`.

Conventions.
- "Finite type `ℂ`-algebra" is `Algebra.FiniteType ℂ _`.
- "`B / b ≅ A`" is an isomorphism of `ℂ`-algebras, `B ⧸ Ideal.span {b} ≃ₐ[ℂ] A`. A ring
  isomorphism would not respect the `ℂ`-structure and is not what a question about `ℂ`-algebras
  asks.
- `B[1/b]` is the localization `Localization.Away b`.
- Mathlib has no depth. Depth is expressed through regular sequences: `RingTheory.Sequence.IsRegular R rs`
  says that `rs` is an `R`-regular sequence on `R`. A Noetherian local ring `R` has depth equal to
  its Krull dimension `ringKrullDim R` iff for every `n : ℕ` with `n ≤ dim R` there is an
  `R`-regular sequence of length `n` inside the maximal ideal (the depth is always at most the
  dimension, so `depth ≥ dim` is the same as `depth = dim`). This is `IsCohenMacaulayLocalRing`.
- A ring is Cohen-Macaulay when all its localizations at primes are Cohen-Macaulay local rings
  (`IsCohenMacaulayRing`). The rings in the question are finitely generated over `ℂ`, hence
  Noetherian, so this is the standard notion.
- (S₂): a Noetherian ring `A` satisfies (S₂) when `depth A_𝔭 ≥ min (2, dim A_𝔭)` for every prime
  `𝔭`. Since a regular sequence of length `n` exists iff `depth ≥ n`, this is `IsS2Ring`: for every
  prime `𝔭` and every `n ≤ 2` with `n ≤ dim A_𝔭`, there is an `A_𝔭`-regular sequence of length `n`
  inside the maximal ideal of `A_𝔭`.
- Ideal-theoretic and dimensional quantities are in `ℕ∞` and `WithBot ℕ∞` as Mathlib gives them.
-/

namespace OMA.S_mo_306718

/-- A local ring `R` is Cohen-Macaulay when its depth equals its Krull dimension: for every
`n : ℕ` with `n ≤ dim R` there is an `R`-regular sequence of length `n` inside the maximal ideal. -/
def IsCohenMacaulayLocalRing (R : Type) [CommRing R] [IsLocalRing R] : Prop :=
  ∀ n : ℕ, ((n : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim R →
    ∃ rs : List R, rs.length = n ∧ (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧
      RingTheory.Sequence.IsRegular R rs

/-- A ring is Cohen-Macaulay when each of its localizations at a prime ideal is a Cohen-Macaulay
local ring. -/
def IsCohenMacaulayRing (R : Type) [CommRing R] : Prop :=
  ∀ (P : Ideal R) [P.IsPrime], IsCohenMacaulayLocalRing (Localization.AtPrime P)

/-- Serre's condition (S₂): for every prime `P`, `depth A_P ≥ min (2, dim A_P)`, written as: for
every `n ≤ 2` with `n ≤ dim A_P` there is an `A_P`-regular sequence of length `n` inside the
maximal ideal of `A_P`. -/
def IsS2Ring (A : Type) [CommRing A] : Prop :=
  ∀ (P : Ideal A) [P.IsPrime] (n : ℕ), n ≤ 2 →
    ((n : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime P) →
    ∃ rs : List (Localization.AtPrime P), rs.length = n ∧
      (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P)) ∧
      RingTheory.Sequence.IsRegular (Localization.AtPrime P) rs

/-- For every finite type `ℂ`-algebra `A` satisfying (S₂), there are a finite type `ℂ`-algebra `B`
and a nonzero divisor `b ∈ B` such that `B / bB ≅ A` as `ℂ`-algebras and `B[1/b]` is
Cohen-Macaulay. -/
theorem main :
    ∀ (A : Type) [CommRing A] [Algebra ℂ A], Algebra.FiniteType ℂ A → IsS2Ring A →
      ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B), Algebra.FiniteType ℂ B ∧
        ∃ b ∈ nonZeroDivisors B, Nonempty ((B ⧸ (Ideal.span {b} : Ideal B)) ≃ₐ[ℂ] A) ∧
          IsCohenMacaulayRing (Localization.Away b) := by
  sorry

end OMA.S_mo_306718
