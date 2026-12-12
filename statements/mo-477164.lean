import Mathlib

/-!
# Splitting in additive categories and the obstruction to a trace

Source: https://mathoverflow.net/questions/477164 (user267839, CC BY-SA)
Credit: @czm111111

We distinguish splitting along the given arrow from the existence of
some copy of the source as a direct summand. The triangle criterion was
suggested in the comments by Dave Benson. We give the entire ideal of
trace degrees as the annihilator of the connecting map. In particular
two traces of coprime degrees suffice, even when neither is invertible.

The last clause uses an abelian category. For every n ≥ 2 one can have
a nonzero composite of degree n without even an abstract summand.
No extra sheaf-theoretic properties beyond the stated trace identity
are presumed here.
-/

noncomputable section

namespace OMA.S_mo_477164

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

def Summand {T : Type*} [Category T] [HasZeroMorphisms T]
    [HasBinaryBiproducts T] {B C : T} (f : B ⟶ C) : Prop :=
  ∃ (D : T) (e : C ≅ B ⊞ D), f ≫ e.hom = biprod.inl

def HasTrace {T : Type*} [Category T] [Preadditive T]
    {B C : T} (f : B ⟶ C) (n : ℤ) : Prop :=
  ∃ r : C ⟶ B, f ≫ r = n • 𝟙 B

theorem main :
    (∀ {T : Type*} [Category T] [Preadditive T] [HasBinaryBiproducts T]
      {B C : T} (f : B ⟶ C),
      (Summand f ↔ HasCokernel f ∧ HasTrace f 1) ∧
      (HasCokernel f → ∀ m n : ℤ, IsCoprime m n → HasTrace f m →
        HasTrace f n → Summand f)) ∧
    (∀ {T : Type*} [Category T] [Preadditive T] [HasZeroObject T]
      [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
      (t : Triangle T), t ∈ distTriang T →
      (∀ n : ℤ, HasTrace t.mor₁ n ↔ n • t.mor₃ = 0) ∧
      (Summand t.mor₁ ↔ t.mor₃ = 0) ∧
      (∀ n : ℤ, HasTrace t.mor₁ n → IsIso (n • 𝟙 t.obj₁) →
        ∃ e : t.obj₂ ≅ t.obj₁ ⊞ t.obj₃,
          t.mor₁ ≫ e.hom = biprod.inl ∧ t.mor₂ = e.hom ≫ biprod.snd) ∧
      (∀ m n : ℤ, IsCoprime m n → HasTrace t.mor₁ m → HasTrace t.mor₁ n →
        Summand t.mor₁)) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ (B C : ModuleCat.{0} ℤ) (f : B ⟶ C),
      HasTrace f n ∧ (n : ℤ) • 𝟙 B ≠ 0 ∧ ∀ g : B ⟶ C, ¬Summand g) := by
  sorry

end OMA.S_mo_477164

end
