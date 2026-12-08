import Mathlib

/-!
# When a monoidal closed category is cartesian closed

Source: https://mathoverflow.net/questions/438215
Credit: @bufoproover

Let C be a symmetric monoidal closed category, with tensor ⊗, tensor unit 1,
internal hom [−, −], and symmetry τ. Suppose:

* For every object X, right tensoring − ⊗ X carries a comonad structure and
  [X, −] carries its adjoint monad structure. The counit and comultiplication
  are mates of the unit and multiplication under the closed adjunction, using
  the symmetry to put the tensor factor X on the right. For every morphism
  F : X ⟶ Y, the transformation with components id ⊗ F preserves the
  comonad structures, and its mate [Y, −] ⟶ [X, −] preserves the monad
  structures. The bundled endofunctors are identified with the named functors
  by natural isomorphisms. No compatibility with tensoring two parameters
  together is assumed.
* The functors − ⊗ 1 and [1, −] are naturally isomorphic to the identity
  functor on C.

The symmetry gives the natural bijections from Hom(A ⊗ B, D) to
Hom(B ⊗ A, D), or, after currying, from Hom(A, [B, D]) to Hom(B, [A, D]).

Do these conditions suffice for ⊗ to be the categorical product, so that
C is cartesian closed? The proposed projections from A ⊗ B are the counit
π at A of the comonad − ⊗ B, and the twist τ from A ⊗ B to B ⊗ A followed
by the counit at B of − ⊗ A. The product condition is that for every
A, B, and X in C and every α : X ⟶ A and β : X ⟶ B, there is exactly one
f : X ⟶ A ⊗ B with these projections α and β. The proposed pairing uses
the diagonal obtained by evaluating the comultiplication of − ⊗ X at 1
and identifying 1 ⊗ X with X. The statement records the expected negative
answer: the hypotheses do not suffice for the proposed cones to be products.
-/

namespace OMA.S_mo_438215

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable def actionAdjunction {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] (X : C) {L R : C ⥤ C}
    (e : L ≅ tensorRight X) (i : R ≅ ihom X) : L ⊣ R := by
  let b : tensorLeft X ≅ tensorRight X :=
    NatIso.ofComponents (fun A => β_ X A) (by
      intro A B f
      exact BraidedCategory.braiding_naturality_right X f)
  exact ((ihom.adjunction X).ofNatIsoLeft (b.trans e.symm)).ofNatIsoRight i.symm

def counitProjection {C : Type*} [Category C] [MonoidalCategory C]
    (G : C → CategoryTheory.Comonad C)
    (e : ∀ X : C, (G X).toFunctor ≅ tensorRight X)
    (A B : C) : A ⊗ B ⟶ A :=
  (e B).inv.app A ≫ (G B).ε.app A

theorem main :
    ¬ (∀ (C : Type*) [Category C] [MonoidalCategory C]
        [SymmetricCategory C] [MonoidalClosed C]
        (G : C → CategoryTheory.Comonad C) (M : C → CategoryTheory.Monad C)
        (e : ∀ X : C, (G X).toFunctor ≅ tensorRight X)
        (i : ∀ X : C, (M X).toFunctor ≅ ihom X),
      let a := fun X => actionAdjunction X (e X) (i X)
      Nonempty (tensorRight (𝟙_ C) ≅ 𝟭 C) →
      Nonempty (ihom (𝟙_ C) ≅ 𝟭 C) →
      (∀ X : C,
        conjugateEquiv (Adjunction.id : (𝟭 C) ⊣ (𝟭 C)) (a X) (G X).ε = (M X).η ∧
        conjugateEquiv ((a X).comp (a X)) (a X) (G X).δ = (M X).μ) →
      (∀ (X Y : C) (f : X ⟶ Y),
        ∃ (g : G X ⟶ G Y) (m : M Y ⟶ M X),
          g.toNatTrans = (e X).hom ≫ (tensoringRight C).map f ≫ (e Y).inv ∧
          m.toNatTrans = conjugateEquiv (a Y) (a X) g.toNatTrans) →
      ∀ A B : C, Nonempty (IsLimit (BinaryFan.mk
        (counitProjection G e A B)
        ((β_ A B).hom ≫ counitProjection G e B A)))) := by
  sorry

end OMA.S_mo_438215
