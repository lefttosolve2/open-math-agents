import Mathlib

/-!
# Equivalence relations, Segal groupoids and groupoid objects in an infinity category

Source: https://mathoverflow.net/questions/398089
Credit: @pankajarm

What is stated:
We formalize the first part of the question, settled in the answer: in any locally small category
with binary products and pullbacks, every internal equivalence relation `(X, R, d₀, d₁, n, τ, m)`
automatically satisfies all the axioms of an internal groupoid (left and right unit laws,
associativity of composition, and left and right inverse laws).

Reading choices:
- Locally small categories are modeled as `Type 1` equipped with `Category.{0}`,
  `Limits.HasBinaryProducts`, and `Limits.HasPullbacks`.
- Following the answer verbatim (nLab definition of an internal equivalence relation and
  Borceux-Janelidze Section 7.1 definition of an internal groupoid), the shared underlying data
  consists of objects `X`, `R`, source/target maps `d₀ d₁ : R ⟶ X`, reflexivity/identity
  `n : X ⟶ R`, symmetry/inversion `τ : R ⟶ R`, and transitivity/composition
  `m : pullback d₁ d₀ ⟶ R`.
- `IsInternalEquivRel` requires `(d₀, d₁) : R ⟶ X × X` to be a monomorphism together with the
  domain/codomain compatibilities for `n`, `τ`, and `m` (conditions (a), (b), (c) of the answer).
- `IsInternalGroupoid` requires the domain/codomain compatibilities together with the internal
  groupoid coherence laws: left and right unit laws, associativity on the iterated pullback of
  composable triples, and left and right inverse laws (axioms (G1)-(G7) of Borceux-Janelidze).

Asks left out:
- The second question comparing Segal groupoids in model topoi with groupoid objects in
  infinity-categories is left out; the first question asking why equivalence relations are
  groupoidal (settled directly in the answer) is formalized in full.

How the source settles it:
Proved in the affirmative: because `(d₀, d₁) : R ⟶ X × X` is a monomorphism, any two parallel
morphisms into `R` with the same compositions into `d₀` and `d₁` are equal, which immediately
forces the left and right unit laws, associativity on `R ×_X R ×_X R`, and the left and right
inverse laws.
-/

namespace OMA.S_mo_398089

open CategoryTheory

/-- The underlying graph and operation data shared by an internal equivalence relation and an
internal groupoid in a category `C` with pullbacks. -/
structure InternalGroupoidData (C : Type 1) [Category.{0} C] [Limits.HasPullbacks C] where
  X : C
  R : C
  d₀ : R ⟶ X
  d₁ : R ⟶ X
  n : X ⟶ R
  τ : R ⟶ R
  m : Limits.pullback d₁ d₀ ⟶ R

/-- Predicate expressing that `D` is an internal equivalence relation in `C`: `(d₀, d₁)` is a
monomorphism and `n`, `τ`, `m` satisfy the reflexivity, symmetry, and transitivity
domain/codomain compatibilities. -/
structure IsInternalEquivRel {C : Type 1} [Category.{0} C] [Limits.HasBinaryProducts C]
    [Limits.HasPullbacks C] (D : InternalGroupoidData C) : Prop where
  mono : Mono (Limits.prod.lift D.d₀ D.d₁)
  id_dom : D.n ≫ D.d₀ = 𝟙 D.X
  id_cod : D.n ≫ D.d₁ = 𝟙 D.X
  inv_dom : D.τ ≫ D.d₀ = D.d₁
  inv_cod : D.τ ≫ D.d₁ = D.d₀
  comp_dom : D.m ≫ D.d₀ = Limits.pullback.fst D.d₁ D.d₀ ≫ D.d₀
  comp_cod : D.m ≫ D.d₁ = Limits.pullback.snd D.d₁ D.d₀ ≫ D.d₁

/-- Predicate expressing that `D` is an internal groupoid in `C` (Borceux-Janelidze Section 7.1):
domain/codomain laws for identity, composition, and inversion together with left/right unit,
associativity, and left/right inverse laws. -/
structure IsInternalGroupoid {C : Type 1} [Category.{0} C] [Limits.HasPullbacks C]
    (D : InternalGroupoidData C) : Prop where
  id_dom : D.n ≫ D.d₀ = 𝟙 D.X
  id_cod : D.n ≫ D.d₁ = 𝟙 D.X
  comp_dom : D.m ≫ D.d₀ = Limits.pullback.fst D.d₁ D.d₀ ≫ D.d₀
  comp_cod : D.m ≫ D.d₁ = Limits.pullback.snd D.d₁ D.d₀ ≫ D.d₁
  inv_dom : D.τ ≫ D.d₀ = D.d₁
  inv_cod : D.τ ≫ D.d₁ = D.d₀
  left_unit :
    Limits.pullback.lift (D.d₀ ≫ D.n) (𝟙 D.R)
      (by rw [Category.assoc, id_cod, Category.comp_id, Category.id_comp]) ≫ D.m = 𝟙 D.R
  right_unit :
    Limits.pullback.lift (𝟙 D.R) (D.d₁ ≫ D.n)
      (by rw [Category.id_comp, Category.assoc, id_dom, Category.comp_id]) ≫ D.m = 𝟙 D.R
  assoc :
    let p₁₂ : Limits.pullback (Limits.pullback.snd D.d₁ D.d₀ ≫ D.d₁) D.d₀ ⟶
        Limits.pullback D.d₁ D.d₀ :=
      Limits.pullback.fst (Limits.pullback.snd D.d₁ D.d₀ ≫ D.d₁) D.d₀
    let p₃ : Limits.pullback (Limits.pullback.snd D.d₁ D.d₀ ≫ D.d₁) D.d₀ ⟶ D.R :=
      Limits.pullback.snd (Limits.pullback.snd D.d₁ D.d₀ ≫ D.d₁) D.d₀
    let p₂₃ : Limits.pullback (Limits.pullback.snd D.d₁ D.d₀ ≫ D.d₁) D.d₀ ⟶
        Limits.pullback D.d₁ D.d₀ :=
      Limits.pullback.lift (p₁₂ ≫ Limits.pullback.snd D.d₁ D.d₀) p₃
        (by rw [Category.assoc]; exact Limits.pullback.condition)
    Limits.pullback.lift (p₁₂ ≫ D.m) p₃
      (by rw [Category.assoc, comp_cod]; exact Limits.pullback.condition) ≫ D.m =
    Limits.pullback.lift (p₁₂ ≫ Limits.pullback.fst D.d₁ D.d₀) (p₂₃ ≫ D.m)
      (by
        rw [Category.assoc, Limits.pullback.condition, Category.assoc, comp_dom,
          ← Category.assoc p₂₃]
        dsimp only [p₂₃]
        rw [Limits.pullback.lift_fst, Category.assoc]) ≫ D.m
  left_inv :
    Limits.pullback.lift D.τ (𝟙 D.R)
      (by rw [inv_cod, Category.id_comp]) ≫ D.m = D.d₁ ≫ D.n
  right_inv :
    Limits.pullback.lift (𝟙 D.R) D.τ
      (by rw [Category.id_comp, inv_dom]) ≫ D.m = D.d₀ ≫ D.n

theorem main :
    ∀ (C : Type 1) [Category.{0} C] [Limits.HasBinaryProducts C] [Limits.HasPullbacks C]
      (D : InternalGroupoidData C),
      IsInternalEquivRel D → IsInternalGroupoid D := by
  sorry

end OMA.S_mo_398089
