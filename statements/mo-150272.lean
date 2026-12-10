import Mathlib

/-!
# Is an integral simple fusion ring, categorifiable?

Source: https://mathoverflow.net/questions/150272
Credit: @nlhoahiep

Question, as the source states it: "Is an integral simple fusion ring, always categorifiable ?"

Conventions (standard readings from Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*):
* A fusion ring (`FusionRing I`, EGNO Definition 3.1.7) is a finite-rank unital based ring,
  encoded by a finite basis index type `I : Type` (`[Fintype I] [DecidableEq I]`), unit basis
  element `one : I`, involution `dual : I → I`, and nonnegative integer structure constants
  `N i j k : ℕ` (representing `b_i * b_j = ∑ k, N i j k • b_k`) satisfying associativity,
  two-sided unitality, anti-involution compatibility `N (dual j) (dual i) (dual k) = N i j k`,
  and the based-ring trace axiom `N i j one = if i = dual j then 1 else 0`. Commutativity is
  not assumed. Since every finite type is in bijection with some `Fin r : Type`, quantifying
  over `I : Type` loses no generality.
* Integrality (`FusionRing.IsIntegral`): a fusion ring is integral iff the Perron–Frobenius
  dimension of every basis element is a positive integer. By EGNO Proposition 3.3.6, the
  Perron–Frobenius dimension is the unique strictly positive ring homomorphism into `ℝ`, so
  integrality is equivalent to the existence of `d : I → ℕ` with `∀ i, 0 < d i`, `d one = 1`,
  and `∀ i j, d i * d j = ∑ k, N i j k * d k`.
* Fusion subring and simplicity (`FusionRing.IsFusionSubring`, `FusionRing.IsSimple`): a fusion
  subring (based subring) is a subset `S : Set I` of basis elements containing `one`, closed
  under `dual`, and closed under fusion (`N i j k ≠ 0 → k ∈ S`). A fusion ring is simple if it
  is nontrivial (`Nontrivial I`, i.e. rank ≥ 2, matching the source's remark that `K₀(Rep(G))`
  is simple iff `G` is a simple group; note that the rank-1 fusion ring is trivially
  categorifiable by `Vec_ℂ`) and has no fusion subring other than `{one}` and `Set.univ`.
* Fusion category and categorifiability (`FusionRing.IsCategorifiable`): we work over `ℂ`,
  the standard base field for fusion categories (by Ocneanu rigidity / Lefschetz principle,
  categorifiability over `ℂ` is equivalent to categorifiability over any algebraically closed
  field of characteristic `0`). A fusion category over `ℂ` is encoded using Mathlib's
  `CategoryTheory` stack as a small category `(C : Type) [Category.{0} C]` equipped with
  `Abelian C`, `Linear ℂ C`, `MonoidalCategory C`, `MonoidalPreadditive C`, `MonoidalLinear ℂ C`,
  `RigidCategory C`, finite-dimensional `Hom` spaces (`∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)`),
  and a complete family of pairwise non-isomorphic simple objects `S : I → C` such that every
  object is isomorphic to a finite biproduct of objects from `S`. Every fusion category is
  equivalent to a small skeletal category, so quantifying over `C : Type` with `Category.{0} C`
  loses no generality.
* "Is the Grothendieck ring of": expressed as a fusion-ring isomorphism `F ≃ K₀(C)` induced by
  the bijection `S : I → C` between `I` and isomorphism classes of simple objects of `C`,
  requiring `S one ≅ 𝟙_ C`, `S (dual i) ≅ (S i)ᘁ`, and (by Schur's lemma over `ℂ`, using
  finite-dimensionality of Hom spaces) `Module.finrank ℂ (S k ⟶ S i ⊗ S j) = N i j k`.

`main` states the positive answer.
-/

namespace OMA.S_mo_150272

open CategoryTheory
open scoped CategoryTheory.MonoidalCategory

/-- A fusion ring (finite-rank unital based ring, EGNO Definition 3.1.7) with distinguished basis
indexed by a finite type `I`, unit `one`, involution `dual`, and nonnegative integer structure
constants `N i j k` satisfying `b_i * b_j = ∑ k, N i j k • b_k`. -/
structure FusionRing (I : Type) [Fintype I] [DecidableEq I] where
  one : I
  dual : I → I
  N : I → I → I → ℕ
  one_mul : ∀ j k, N one j k = if j = k then 1 else 0
  mul_one : ∀ i k, N i one k = if i = k then 1 else 0
  mul_assoc : ∀ i j k l, ∑ m, N i j m * N m k l = ∑ m, N j k m * N i m l
  dual_dual : ∀ i, dual (dual i) = i
  dual_one : dual one = one
  dual_mul : ∀ i j k, N (dual j) (dual i) (dual k) = N i j k
  mul_eq_one : ∀ i j, N i j one = if i = dual j then 1 else 0

/-- A fusion ring is integral if the Perron–Frobenius dimension of every basis element is a
positive integer, equivalently if there is a positive integer-valued ring homomorphism
`d : I → ℕ`. -/
def FusionRing.IsIntegral {I : Type} [Fintype I] [DecidableEq I] (F : FusionRing I) : Prop :=
  ∃ d : I → ℕ, (∀ i, 0 < d i) ∧ d F.one = 1 ∧ ∀ i j, d i * d j = ∑ k, F.N i j k * d k

/-- A fusion subring (based subring) of `F` is a subset of basis elements containing `one`,
closed under `dual`, and closed under fusion. -/
def FusionRing.IsFusionSubring {I : Type} [Fintype I] [DecidableEq I]
    (F : FusionRing I) (S : Set I) : Prop :=
  F.one ∈ S ∧
  (∀ i ∈ S, F.dual i ∈ S) ∧
  (∀ i ∈ S, ∀ j ∈ S, ∀ k, F.N i j k ≠ 0 → k ∈ S)

/-- A fusion ring is simple if it is nontrivial (rank ≥ 2) and has no fusion subring other than
`{one}` and `Set.univ`. -/
def FusionRing.IsSimple {I : Type} [Fintype I] [DecidableEq I] (F : FusionRing I) : Prop :=
  Nontrivial I ∧ ∀ S : Set I, F.IsFusionSubring S → S = {F.one} ∨ S = Set.univ

/-- A fusion ring `F` is categorifiable if it is isomorphic as a fusion ring to the Grothendieck
ring of a `ℂ`-linear fusion category. -/
def FusionRing.IsCategorifiable {I : Type} [Fintype I] [DecidableEq I]
    (F : FusionRing I) : Prop :=
  ∃ (C : Type) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℂ C)
    (_ : MonoidalCategory C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C)
    (_ : RigidCategory C),
    have : Limits.HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    (∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) ∧
    ∃ S : I → C,
      (∀ i, Simple (S i)) ∧
      (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
      (∀ X : C, ∃ (n : ℕ) (f : Fin n → I),
        Nonempty (X ≅ Limits.biproduct fun k : Fin n => S (f k))) ∧
      Nonempty (S F.one ≅ 𝟙_ C) ∧
      (∀ i, Nonempty (S (F.dual i) ≅ HasRightDual.rightDual (S i))) ∧
      (∀ i j k, Module.finrank ℂ (S k ⟶ S i ⊗ S j) = F.N i j k)

theorem main :
    ∀ (I : Type) [Fintype I] [DecidableEq I] (F : FusionRing I),
      F.IsIntegral → F.IsSimple → F.IsCategorifiable := by
  sorry

end OMA.S_mo_150272
