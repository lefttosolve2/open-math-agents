import Mathlib

/-!
Source: https://mathoverflow.net/questions/347988

The main question asks whether regular functions on the real multiplication
frame bundle all extend to the underlying vector bundle. This condition is
local on the base. On an affine patch where the module with real
multiplication is framed, it is the algebra R tensor the ring of integers
of F, viewed as a module of rank one over itself. Its underlying vector
bundle has polynomial coordinate ring in a basis over R. A point is a
frame exactly when multiplication by that point is invertible. The matrix
of multiplication by the universal element gives the determinant that
defines the frame open set and its localization. Surjectivity of
restriction is the proposed extension of all regular functions.

The MathOverflow reply proposes a different formula based on a product
of one-variable Laurent algebras, which does not compute the coordinate
algebra of the restriction of scalars. The separate question about the
frame bundle of a vector bundle without real multiplication is not part
of this conjecture.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_347988

open NumberField
open scoped TensorProduct

noncomputable def frameMatrix {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {d : ℕ} (b : Module.Basis (Fin d) R A) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) R) :=
  Matrix.of fun i j => ∑ k, MvPolynomial.X k * MvPolynomial.C (b.repr (b k * b j) i)

noncomputable def frameDet {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {d : ℕ} (b : Module.Basis (Fin d) R A) : MvPolynomial (Fin d) R :=
  (frameMatrix b).det

theorem main :
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F],
      1 < Module.finrank ℚ F →
      ∀ (R : Type) [CommRing R]
        (b : Module.Basis (Fin (Module.finrank ℚ F)) R (R ⊗[ℤ] (𝓞 F))),
        Function.Surjective
          (algebraMap (MvPolynomial (Fin (Module.finrank ℚ F)) R)
            (Localization.Away (frameDet b))) := by
  sorry

end OMA.S_mo_347988
