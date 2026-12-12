import Mathlib

/-!
# Multiplicative kernels turn Day convolution into multiplication

Source https://mathoverflow.net/questions/481161 (Steven Schaefer).
Construction after Brian Day, Monoidal functor categories and graphic
Fourier transforms, Theory and Applications of Categories 25 (2011), 118–141.
Formalization by Lozio.

Here C denotes the opposite of the indexing category for presheaves.
One frequency of the transform is specified by a contravariant kernel K
on C. Its transform of P is the coend of P(X) × K(X), presented by
generators and relations. A family of such kernels gives pointwise
Cartesian multiplication by applying the theorem at each frequency.

We ask for a natural convolution formula with its action on generators,
under a natural multiplicative splitting of the kernel. The formula
uses the actual pointwise left Kan extension defining Day convolution.
We also ask what obstructs inversion. For *any* family of Set-valued
frequencies taking convolution to products, even without unit or
coherence hypotheses, recovery up to isomorphism forces right divisibility
for convolution to be antisymmetric on isomorphism classes. In particular
a nontrivial invertible object cannot be distinguished from the unit.
-/

namespace OMA.S_mo_481161

open CategoryTheory MonoidalCategory DayConvolution Opposite

universe u

variable {C : Type u} [Category.{u} C]

abbrev Generator (K : Cᵒᵖ ⥤ Type u) (P : C ⥤ Type u) :=
  Σ X : C, P.obj X × K.obj (op X)

def Slide (K : Cᵒᵖ ⥤ Type u) (P : C ⥤ Type u) (a b : Generator K P) : Prop :=
  ∃ (X Y : C) (f : X ⟶ Y) (p : P.obj X) (k : K.obj (op Y)),
    a = ⟨Y, P.map f p, k⟩ ∧ b = ⟨X, p, K.map f.op k⟩

def Transform (K : Cᵒᵖ ⥤ Type u) (P : C ⥤ Type u) :=
  Quot (Slide K P)

def sample (K : Cᵒᵖ ⥤ Type u) (P : C ⥤ Type u) (X : C)
    (p : P.obj X) (k : K.obj (op X)) : Transform K P :=
  Quot.mk _ ⟨X, p, k⟩

def fourier (K : Cᵒᵖ ⥤ Type u) : (C ⥤ Type u) ⥤ Type u where
  obj := Transform K
  map {P Q} f := ↾Quot.lift
    (fun a : Generator K P => sample K Q a.1 (f.app a.1 a.2.1) a.2.2)
    (by
      rintro a b ⟨X,Y,g,p,k,rfl,rfl⟩
      change sample K Q Y (f.app Y (P.map g p)) k =
        sample K Q X (f.app X p) (K.map g.op k)
      rw [f.naturality_apply]
      exact Quot.sound ⟨X,Y,g,f.app X p,k,rfl,rfl⟩)
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro a
    refine Quot.inductionOn a ?_
    rintro ⟨X,p,k⟩
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    refine Quot.inductionOn a ?_
    rintro ⟨X,p,k⟩
    rfl

variable [MonoidalCategory C]

def Frequency (T : (C ⥤ Type u) → Type u) : Prop :=
  (∀ P Q, (P ≅ Q) → Nonempty (T P ≃ T Q)) ∧
  (∀ (P Q : C ⥤ Type u) [DayConvolution P Q], Nonempty (T (P ⊛ Q) ≃ T P × T Q))

def Separates {I : Type u} (T : I → (C ⥤ Type u) → Type u) : Prop :=
  ∀ P Q, (∀ i, Nonempty (T i P ≃ T i Q)) → Nonempty (P ≅ Q)

def Formula (K : Cᵒᵖ ⥤ Type u)
    (split : ∀ X Y : C, K.obj (op (X ⊗ Y)) ≃ K.obj (op X) × K.obj (op Y))
    (P Q : C ⥤ Type u) [DayConvolution P Q]
    (e : Transform K (P ⊛ Q) ≃ Transform K P × Transform K Q) : Prop :=
  ∀ (X Y : C) (p : P.obj X) (q : Q.obj Y) (k : K.obj (op (X ⊗ Y))),
    e (sample K (P ⊛ Q) (X ⊗ Y) ((unit P Q).app (X, Y) (p, q)) k) =
      (sample K P X p (split X Y k).1, sample K Q Y q (split X Y k).2)

theorem main :
    (∀ (K : Cᵒᵖ ⥤ Type u)
      (split : ∀ X Y : C, K.obj (op (X ⊗ Y)) ≃ K.obj (op X) × K.obj (op Y))
      (nat : ∀ {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y')
        (k : K.obj (op (X' ⊗ Y'))),
        split X Y (K.map (f ⊗ₘ g).op k) =
          (K.map f.op (split X' Y' k).1, K.map g.op (split X' Y' k).2)),
      Frequency (Transform K) ∧
      (∀ (P Q : C ⥤ Type u) [DayConvolution P Q], ∃ e, Formula K split P Q e) ∧
      (∀ (P Q R S : C ⥤ Type u) [DayConvolution P Q] [DayConvolution R S]
        (f : P ⟶ R) (g : Q ⟶ S) (e : Transform K (P ⊛ Q) ≃ Transform K P × Transform K Q)
        (e' : Transform K (R ⊛ S) ≃ Transform K R × Transform K S),
        Formula K split P Q e → Formula K split R S e' →
        ∀ a, e' ((fourier K).map (DayConvolution.map f g) a) =
          ((fourier K).map f (e a).1, (fourier K).map g (e a).2))) ∧
    (∀ (I : Type u) (T : I → (C ⥤ Type u) → Type u),
      (∀ i, Frequency (T i)) → Separates T →
      ∀ (A B X Y : C ⥤ Type u) [DayConvolution A X] [DayConvolution B Y],
        (A ⊛ X ≅ B) → (B ⊛ Y ≅ A) → Nonempty (A ≅ B)) := by
  sorry

end OMA.S_mo_481161
