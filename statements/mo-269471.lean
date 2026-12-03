import Mathlib

/-!
# Looking for a weakly Lindelöf Tychonoff Moore non-ccc space

Source: https://mathoverflow.net/questions/269471 (Paul, CC BY-SA 3.0).
Credit: @jeremyfo

The source: is there a weakly Lindelöf Tychonoff Moore non-ccc space? Here ccc denotes the
countable chain condition; a space `X` is called weakly Lindelöf if for any open cover `𝒰` of
`X` there is a countable subset `𝒱 ⊆ 𝒰` such that `⋃ 𝒱` is dense in `X`.

`main` states that such a space exists, as the question is asked. A negative answer is a proof
of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Tychonoff is Mathlib's `T35Space`.
* A Moore space is a regular Hausdorff space with a development: a sequence of open covers
  `𝒢 n` such that for every point `x` and every open set `U` containing `x` there is `n` with
  `St(x, 𝒢 n) ⊆ U`, where `St(x, 𝒢 n)` is the union of the members of `𝒢 n` containing `x`.
  Regular Hausdorff is part of Tychonoff, so `main` asks for a development.
* The countable chain condition: every family of pairwise disjoint nonempty open sets is
  countable.
* The space is taken in `Type`.
-/

namespace OMA.S_mo_269471

/-- `X` has a development: a sequence of open covers `𝒢 n` such that the stars `St(x, 𝒢 n)`
form a neighbourhood base at each point `x`. -/
def HasDevelopment (X : Type) [TopologicalSpace X] : Prop :=
  ∃ 𝒢 : ℕ → Set (Set X), (∀ n, ∀ G ∈ 𝒢 n, IsOpen G) ∧ (∀ n, ⋃₀ 𝒢 n = Set.univ) ∧
    ∀ (x : X) (U : Set X), IsOpen U → x ∈ U → ∃ n, ⋃₀ {G ∈ 𝒢 n | x ∈ G} ⊆ U

/-- Weakly Lindelöf: every open cover has a countable subfamily with dense union. -/
def WeaklyLindelof (X : Type) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
    ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ 𝒱.Countable ∧ Dense (⋃₀ 𝒱)

/-- The countable chain condition: every family of pairwise disjoint nonempty open sets is
countable. -/
def CCC (X : Type) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → 𝒰.PairwiseDisjoint id → 𝒰.Countable

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T35Space X ∧ HasDevelopment X ∧ WeaklyLindelof X ∧ ¬ CCC X := by
  sorry

end OMA.S_mo_269471
