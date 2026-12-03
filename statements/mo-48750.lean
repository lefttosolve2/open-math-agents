import Mathlib

namespace OMA.S_mo_48750

open scoped TensorProduct

noncomputable def toRes {F E : Type} [Field F] [Field E] [Algebra F E] (x : Eˣ) :
    (E ⊗[F] F)ˣ :=
  Units.map (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[F] F).toMonoidHom x

structure Subtorus (F E : Type) [Field F] [Field E] [Algebra F E] where
  pts : ∀ (A : Type) [CommRing A] [Algebra F A], Subgroup (E ⊗[F] A)ˣ
  natural : ∀ {A B : Type} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    (f : A →ₐ[F] B) (x : (E ⊗[F] A)ˣ),
    x ∈ pts A →
      Units.map (Algebra.TensorProduct.map (AlgHom.id F E) f).toMonoidHom x ∈ pts B
  isSplit : ∃ (dim : ℕ) (K : Type) (_ : Field K) (_ : Algebra F K)
    (_ : FiniteDimensional F K),
    ∃ iso : (∀ (A : Type) [CommRing A] [Algebra F A] [Algebra K A]
      [IsScalarTower F K A], pts A ≃* (Fin dim → Aˣ)),
      ∀ {A B : Type} [CommRing A] [Algebra F A] [Algebra K A] [IsScalarTower F K A]
        [CommRing B] [Algebra F B] [Algebra K B] [IsScalarTower F K B]
        (f : A →ₐ[K] B) (x : pts A),
        iso B ⟨Units.map (Algebra.TensorProduct.map (AlgHom.id F E)
          (f.restrictScalars F)).toMonoidHom x.1,
          natural (f.restrictScalars F) x.1 x.2⟩ =
          fun i => Units.map f.toMonoidHom (iso A x i)

def IsAnisotropic {F E : Type} [Field F] [Field E] [Algebra F E] (S : Subtorus F E) : Prop :=
  ∀ (χ : ∀ (A : Type) [CommRing A] [Algebra F A], S.pts A →* Aˣ),
    (∀ {A B : Type} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
      (f : A →ₐ[F] B) (x : S.pts A),
      χ B ⟨Units.map (Algebra.TensorProduct.map (AlgHom.id F E) f).toMonoidHom x.1,
        S.natural f x.1 x.2⟩ = Units.map f.toMonoidHom (χ A x)) →
    ∀ (A : Type) [CommRing A] [Algebra F A] (x : S.pts A), χ A x = 1

def IsElliptic {F E : Type} [Field F] [Field E] [Algebra F E] (S : Subtorus F E) : Prop :=
  ∀ W : Submodule F E,
    (∀ x : Eˣ, toRes x ∈ S.pts F → ∀ w ∈ W, (x : E) * w ∈ W) → W = ⊥ ∨ W = ⊤

theorem main :
    ∀ {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra.IsSeparable F E]
      [FiniteDimensional F E],
      2 ≤ Module.finrank F E →
      ∀ (S : Subtorus F E), IsAnisotropic S → IsElliptic S →
        ∃ L : IntermediateField F E, L ≠ ⊤ ∧
          ∀ x : Eˣ, toRes x ∈ S.pts F ↔ Algebra.norm L (x : E) = 1 := by
  sorry

end OMA.S_mo_48750
