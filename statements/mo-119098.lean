import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Set.Image

namespace OMA.S_mo_119098

open scoped nonZeroDivisors

/-
Source: https://mathoverflow.net/questions/119098
Question by Sayan, with the universal-property argument suggested by
Martin Brandenburg. The presentation below is Xin Li's full ring
C*-algebra from Definition 3.2 of https://arxiv.org/abs/0905.4861.

A compatible map sends regular elements to regular elements and carries
an affine-invariant algebra of subsets to the target algebra of subsets
by a unital Boolean map intertwining the affine actions. The output maps
are unital complex star-algebra homomorphisms. The inclusion of the integers
into the rationals obstructs unrestricted generator-preserving functoriality.
-/

def affine {R : Type} [Ring R] (a b : R) (X : Set R) : Set R :=
  (fun x => a + b * x) '' X

structure Family (R : Type) [Ring R] where
  sets : Set (Set R)
  univ_mem : Set.univ ∈ sets
  inter_mem : ∀ {X Y}, X ∈ sets → Y ∈ sets → X ∩ Y ∈ sets
  union_mem : ∀ {X Y}, X ∈ sets → Y ∈ sets → X ∪ Y ∈ sets
  compl_mem : ∀ {X}, X ∈ sets → Xᶜ ∈ sets
  affine_mem : ∀ (a : R) (b : R⁰) {X}, X ∈ sets → affine a b.val X ∈ sets

namespace Family

def whole {R : Type} [Ring R] (C : Family R) : C.sets := ⟨_, C.univ_mem⟩

def inter {R : Type} [Ring R] (C : Family R) (X Y : C.sets) : C.sets :=
  ⟨_, C.inter_mem X.property Y.property⟩

def union {R : Type} [Ring R] (C : Family R) (X Y : C.sets) : C.sets :=
  ⟨_, C.union_mem X.property Y.property⟩

def act {R : Type} [Ring R] (C : Family R) (a : R) (b : R⁰) (X : C.sets) : C.sets :=
  ⟨_, C.affine_mem a b X.property⟩

end Family

structure Representation {R : Type} [Ring R] (C : Family R) (A : Type) [CStarAlgebra A] where
  u : R → A
  s : R⁰ → A
  p : C.sets → A
  unitaries : ∀ a, star (u a) * u a = 1 ∧ u a * star (u a) = 1
  isometries : ∀ b, star (s b) * s b = 1
  selfAdjoint : ∀ X, star (p X) = p X
  affine_mul : ∀ a c b d, u a * s b * u c * s d = u (a + b.val * c) * s (b * d)
  covariance : ∀ a b X, (u a * s b) * p X * star (u a * s b) = p (C.act a b X)
  whole : p C.whole = 1
  inter : ∀ X Y, p X * p Y = p (C.inter X Y)
  union : ∀ X Y, Disjoint X.val Y.val → p (C.union X Y) = p X + p Y

def Universal {R A : Type} [Ring R] [CStarAlgebra A] {C : Family R}
    (P : Representation C A) : Prop :=
  ∀ (B : Type) [CStarAlgebra B] (Q : Representation C B),
    ∃! H : A →⋆ₐ[ℂ] B,
      (∀ a, H (P.u a) = Q.u a) ∧ (∀ b, H (P.s b) = Q.s b) ∧
        (∀ X, H (P.p X) = Q.p X)

structure Compatible {R S : Type} [Ring R] [Ring S] (C : Family R) (D : Family S)
    (f : R →+* S) where
  regular : ∀ (b : R⁰), f b.val ∈ (S⁰ : Submonoid S)
  subsets : C.sets → D.sets
  whole : subsets C.whole = D.whole
  inter : ∀ X Y, subsets (C.inter X Y) = D.inter (subsets X) (subsets Y)
  union : ∀ X Y, subsets (C.union X Y) = D.union (subsets X) (subsets Y)
  disjoint : ∀ X Y, Disjoint X.val Y.val → Disjoint (subsets X).val (subsets Y).val
  affine : ∀ a b X, subsets (C.act a b X) = D.act (f a) ⟨f b.val, regular b⟩ (subsets X)

namespace Compatible

def identity {R : Type} [Ring R] (C : Family R) : Compatible C C (RingHom.id R) where
  regular := Subtype.property
  subsets := id
  whole := rfl
  inter := fun _ _ => rfl
  union := fun _ _ => rfl
  disjoint := fun _ _ h => h
  affine := fun _ _ _ => rfl

def comp {R S T : Type} [Ring R] [Ring S] [Ring T] {C : Family R}
    {D : Family S} {E : Family T} {f : R →+* S} {g : S →+* T}
    (k : Compatible D E g) (h : Compatible C D f) : Compatible C E (g.comp f) where
  regular := fun b => k.regular ⟨f b.val, h.regular b⟩
  subsets := k.subsets ∘ h.subsets
  whole := by simp only [Function.comp_apply, h.whole, k.whole]
  inter := fun X Y => by simp only [Function.comp_apply, h.inter, k.inter]
  union := fun X Y => by simp only [Function.comp_apply, h.union, k.union]
  disjoint := fun X Y hXY => k.disjoint _ _ (h.disjoint X Y hXY)
  affine := fun a b X => by simp only [Function.comp_apply, h.affine, k.affine]; rfl

end Compatible

def Induces {R S A B : Type} [Ring R] [Ring S] [CStarAlgebra A] [CStarAlgebra B]
    {C : Family R} {D : Family S} (P : Representation C A) (Q : Representation D B)
    (f : R →+* S) (h : Compatible C D f) (H : A →⋆ₐ[ℂ] B) : Prop :=
  (∀ a, H (P.u a) = Q.u (f a)) ∧
  (∀ b, H (P.s b) = Q.s ⟨f b.val, h.regular b⟩) ∧
  (∀ X, H (P.p X) = Q.p (h.subsets X))

theorem main :
    (∀ {R S A B : Type} [Ring R] [Ring S] [CStarAlgebra A] [CStarAlgebra B]
      {C : Family R} {D : Family S} (P : Representation C A) (Q : Representation D B)
      (f : R →+* S) (h : Compatible C D f), Universal P → ∃! H, Induces P Q f h H) ∧
    (∀ {R A : Type} [Ring R] [CStarAlgebra A] {C : Family R} (P : Representation C A),
      Induces P P (RingHom.id R) (Compatible.identity C) (StarAlgHom.id ℂ A)) ∧
    (∀ {R S T A B L : Type} [Ring R] [Ring S] [Ring T]
      [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra L]
      {C : Family R} {D : Family S} {E : Family T}
      (P : Representation C A) (Q : Representation D B) (V : Representation E L)
      {f : R →+* S} {g : S →+* T} (h : Compatible C D f) (k : Compatible D E g)
      {F : A →⋆ₐ[ℂ] B} {K : B →⋆ₐ[ℂ] L},
      Induces P Q f h F → Induces Q V g k K → Induces P V (g.comp f) (k.comp h) (K.comp F)) ∧
    (∀ {A B : Type} [CStarAlgebra A] [CStarAlgebra B] [Nontrivial B]
      {C : Family ℤ} {D : Family ℚ} (P : Representation C A) (Q : Representation D B),
      ¬ ∃ H : A →⋆ₐ[ℂ] B,
        (∀ a : ℤ, H (P.u a) = Q.u (a : ℚ)) ∧
        (∀ b : ℤ⁰, ∀ hb : (b.val : ℚ) ∈ (ℚ⁰ : Submonoid ℚ),
          H (P.s b) = Q.s ⟨b.val, hb⟩)) := by
  sorry

end OMA.S_mo_119098
