import Mathlib

/-!
# Ordinary coends for Yoneda extensions

Source https://mathoverflow.net/questions/254524 (fosco).
Formalization by Lozio.

We address the separate final question about coends for ordinary Ext
and higher Yoneda Ext. In an abelian category with enough projectives,
in particular in module categories, the Yoneda product has the cowedge
universal property in every pair of degrees p and q. We state it both
on underlying sets and for biadditive cowedges, the latter giving the
coend of the tensor products of the two abelian groups over the integers.
For p=q=0 this is the Hom composition formula in the question. Taking p=1
builds the higher groups successively out of first extensions.

For degree one we also give a formula with no Ext group in the input.
For a projective presentation K → P → X, Ext¹(X,Y) is the orbit coend
of Hom(K,Y) by translations by the restrictions of Hom(P,Y). This is
the ordinary coend over the one-object group category Hom(P,Y), with
one action trivial. The explicit cowedge is pushforward of the given
extension. No assertion about a complex-level derived coend or Tor is
made here.
-/

namespace OMA.S_mo_254524

open CategoryTheory CategoryTheory.Abelian

universe w v u z

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- Dinaturality in the intermediate object, spelled out for the contravariant
second and covariant first Ext factor. -/
def BalancedFamily (X Y : C) (p q : ℕ) {D : Type z}
    (c : ∀ A : C, Ext X A p → Ext A Y q → D) : Prop :=
  ∀ (A B : C) (f : A ⟶ B) (a : Ext X A p) (b : Ext B Y q),
    c B (a.comp (Ext.mk₀ f) (add_zero p)) b =
      c A a ((Ext.mk₀ f).comp b (zero_add q))

theorem main :
    ∀ (C : Type u) [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughProjectives C],
      (∀ (X Y : C) (p q : ℕ),
        BalancedFamily X Y p q (fun _ a b => a.comp b rfl) ∧
        (∀ (D : Type z) (c : ∀ A : C, Ext X A p → Ext A Y q → D),
          BalancedFamily X Y p q c →
          ∃! k : Ext X Y (p+q) → D,
            ∀ (A : C) (a : Ext X A p) (b : Ext A Y q), k (a.comp b rfl) = c A a b) ∧
        (∀ (D : Type z) [AddCommGroup D] (c : ∀ A : C, Ext X A p →+ Ext A Y q →+ D),
          BalancedFamily X Y p q (fun A a b => c A a b) →
          ∃! k : Ext X Y (p+q) →+ D,
            ∀ (A : C) (a : Ext X A p) (b : Ext A Y q), k (a.comp b rfl) = c A a b)) ∧
      (∀ (S : ShortComplex C) (h : S.ShortExact) [Projective S.X₂] (Y : C),
        let δ := fun f : S.X₁ ⟶ Y => h.extClass.comp (Ext.mk₀ f) (add_zero 1)
        (∀ (f : S.X₁ ⟶ Y) (g : S.X₂ ⟶ Y), δ (f + (S.f ≫ g)) = δ f) ∧
        ∀ (D : Type z) (t : (S.X₁ ⟶ Y) → D),
          (∀ (f : S.X₁ ⟶ Y) (g : S.X₂ ⟶ Y), t (f + (S.f ≫ g)) = t f) →
          ∃! k : Ext S.X₃ Y 1 → D, ∀ f, k (δ f) = t f) := by
  sorry

end OMA.S_mo_254524
