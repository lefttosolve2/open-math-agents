import Mathlib

/-!
# Epimorphisms of left exact pointed-set-valued functors

Source: https://mathoverflow.net/questions/158936
Credit: @czm111111

We work directly with C = B^Str, assumed in the question to be a
strong belian category. In fact we only need its zero object, binary
products, kernels, cokernels and invertible coimage-image comparisons.
It is important to state these hypotheses on C, since restricting to
a wide subcategory need not retain products.

Take M to consist of functors in which zero is detected by maps to
left exact functors. This includes every subfunctor of a product of
left exact functors. We also characterize when the optional Serre
condition is possible. Even closure under pointwise quotients alone
forces every Lex epimorphism to be pointwise onto, and in this case
the whole functor category works.

Lex is a full subcategory. We spell out right cancellation within
it and use the defining universal property of the ambient cokernel
to test vanishing of all maps from that cokernel to a target.
-/

namespace OMA.S_mo_158936

open CategoryTheory CategoryTheory.Limits

universe v u w

variable {C : Type u} [Category.{v} C]

def Strong (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [HasKernels C] [HasCokernels C] : Prop :=
  ∀ {X Y : C} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f)

def Null {F G : C ⥤ Pointed.{w}} (a : F ⟶ G) : Prop :=
  ∀ X, (a.app X).toFun = fun _ => (G.obj X).point

def Separated (M : C ⥤ Pointed.{w}) : Prop :=
  ∀ X (x : M.obj X), (∀ (Z : C ⥤ Pointed.{w}), PreservesFiniteLimits Z →
    ∀ b : M ⟶ Z, (b.app X).toFun x = (Z.obj X).point) → x = (M.obj X).point

def LexEpi {F G : C ⥤ Pointed.{w}} (a : F ⟶ G) : Prop :=
  ∀ (Z : C ⥤ Pointed.{w}), PreservesFiniteLimits Z →
    ∀ b c : G ⟶ Z, a ≫ b = a ≫ c → b = c

def Onto {F G : C ⥤ Pointed.{w}} (a : F ⟶ G) : Prop :=
  ∀ X, Function.Surjective (a.app X).toFun

def Test (M : (C ⥤ Pointed.{w}) → Prop) : Prop :=
  (∀ Z, PreservesFiniteLimits Z → M Z) ∧
  ∀ (F G : C ⥤ Pointed.{w}), PreservesFiniteLimits F → PreservesFiniteLimits G →
    ∀ a : F ⟶ G, LexEpi a ↔ ∀ Z, M Z → ∀ b : G ⟶ Z, Null (a ≫ b) → Null b

def QuotClosed (M : (C ⥤ Pointed.{w}) → Prop) : Prop :=
  ∀ (F G : C ⥤ Pointed.{w}), M F → ∀ a : F ⟶ G, Onto a → M G

theorem main :
    (∀ (A : Type u) [Category.{v} A] [HasZeroMorphisms A] [HasZeroObject A]
      [HasBinaryProducts A] [HasKernels A] [HasCokernels A], Strong A →
        Test (C := A) (fun Z : A ⥤ Pointed.{w} => Separated Z)) ∧
    (∀ (A : Type u) [Category.{v} A],
      ((∃ M : (A ⥤ Pointed.{w}) → Prop, Test M ∧ QuotClosed M) ↔
        ∀ (F G : A ⥤ Pointed.{w}), PreservesFiniteLimits F → PreservesFiniteLimits G →
          ∀ a : F ⟶ G, LexEpi a → Onto a) ∧
      ((∃ M : (A ⥤ Pointed.{w}) → Prop, Test M ∧ QuotClosed M) →
        Test (fun _ : A ⥤ Pointed.{w} => True))) := by
  sorry

end OMA.S_mo_158936
