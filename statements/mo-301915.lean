import Mathlib

/-!
# Bisimplicial sets and homology

Source: https://mathoverflow.net/questions/301915
Credit: @pankajarm

What is stated:
We refute both halves of the asker's proposed proposition for bisimplicial sets:
1. It is NOT true that if a morphism `f : X ⟶ Y` of bisimplicial sets induces a
   surjection on integral homology `H_k(X_{•,n}, ℤ) → H_k(Y_{•,n}, ℤ)` for all `n, k`,
   then the induced map on diagonal simplicial sets `H_k(DX, ℤ) → H_k(DY, ℤ)` is surjective
   for all `k`.
2. It is NOT true that if `f : X ⟶ Y` induces an injection on integral homology
   `H_k(X_{•,n}, ℤ) → H_k(Y_{•,n}, ℤ)` for all `n, k`, then the induced map
   `H_k(DX, ℤ) → H_k(DY, ℤ)` is injective for all `k`.

Reading choices:
- A bisimplicial set `X_{•,•}` is formalized as `SimplicialObject SSet.{0}`, where
  `X.obj (Opposite.op ⦋n⦌)` is the simplicial set `X_{•,n}`.
- The diagonal simplicial set `DX` is defined explicitly via the functor
  `diag : SimplicialObject SSet.{0} ⥤ SSet.{0}` sending `X` to `[n] ↦ (X.obj (op [n])).obj (op [n])`.
- Integral homology `H_k(K, ℤ)` of a simplicial set `K` is Mathlib's
  `SSet.homology K (AddCommGrpCat.of ℤ) k`, and the induced homomorphism is `SSet.homologyMap`.

Asks left out:
- The first theorem mentioned by the asker (the isomorphism version, which is true by
  Goerss-Jardine Prop. IV.1.9) and the request for similar results in the literature are
  left out; we settle the asker's proposed surjectivity and injectivity generalizations.

How the source settles it:
The posted answer confirms the isomorphism theorem in the affirmative. Here we settle
the asker's proposed surjectivity and injectivity propositions in the negative using
bisimplicial sets constant in the first simplicial direction (whose diagonals recover any
chosen morphism of simplicial sets `A ⟶ B` while levelwise maps are split epi or split mono):
taking `Δ[1] ↠ Δ[1]/∂Δ[1]` refutes surjectivity in `H_1`, and taking `const Bool ↪ Δ[1]`
refutes injectivity in `H_0`.
-/

namespace OMA.S_mo_301915

open CategoryTheory Simplicial

/-- The diagonal functor from bisimplicial sets to simplicial sets,
sending `X_{•,•}` to `[n] ↦ X_{n,n}`. -/
def diag : SimplicialObject SSet.{0} ⥤ SSet.{0} where
  obj X :=
    { obj := fun Δ => (X.obj Δ).obj Δ
      map := fun {Δ₁ Δ₂} f => (X.obj Δ₁).map f ≫ (X.map f).app Δ₂
      map_id := fun Δ => by simp
      map_comp := fun {Δ₁ Δ₂ Δ₃} f g => by
        simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
        congr 1
        rw [← Category.assoc, (X.map f).naturality g, Category.assoc] }
  map {X Y} φ :=
    { app := fun Δ => (φ.app Δ).app Δ
      naturality := fun Δ₁ Δ₂ f => by
        simp only [Category.assoc]
        rw [← NatTrans.comp_app, φ.naturality f, NatTrans.comp_app, ← Category.assoc,
          (φ.app Δ₁).naturality f, Category.assoc] }
  map_id X := by ext Δ x; rfl
  map_comp φ ψ := by ext Δ x; rfl

theorem main :
    (¬ ∀ (X Y : SimplicialObject SSet.{0}) (f : X ⟶ Y),
      (∀ (n k : ℕ), Function.Surjective
        (SSet.homologyMap (f.app (Opposite.op ⦋n⦌)) (AddCommGrpCat.of ℤ) k)) →
      ∀ (k : ℕ), Function.Surjective
        (SSet.homologyMap (diag.map f) (AddCommGrpCat.of ℤ) k)) ∧
    (¬ ∀ (X Y : SimplicialObject SSet.{0}) (f : X ⟶ Y),
      (∀ (n k : ℕ), Function.Injective
        (SSet.homologyMap (f.app (Opposite.op ⦋n⦌)) (AddCommGrpCat.of ℤ) k)) →
      ∀ (k : ℕ), Function.Injective
        (SSet.homologyMap (diag.map f) (AddCommGrpCat.of ℤ) k)) := by
  sorry

end OMA.S_mo_301915
