import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Complex.Basic

/-!
# Projective points under base change by a field automorphism

MathOverflow question 177644.
https://mathoverflow.net/questions/177644

For base change along the spectrum map of the inverse automorphism, the new equations
have inverse-twisted coefficients. On complex projective points the projection back to the
original variety applies the forward automorphism to the homogeneous coordinates.
The equality for degree-zero fractions describes this correspondence on each
standard affine chart where the selected coordinate is nonzero.
-/

namespace OMA.S_mo_177644

open scoped LinearAlgebra.Projectivization

def projectiveZeros {n m : ℕ} (F : Fin m → MvPolynomial (Fin (n + 1)) ℂ) :
    Set (ℙ ℂ (Fin (n + 1) → ℂ)) :=
  {p | ∃ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ v hv = p ∧ ∀ i, MvPolynomial.eval v (F i) = 0}

theorem main : ∀ {n m : ℕ} (σ : ℂ ≃+* ℂ) (F : Fin m → MvPolynomial (Fin (n + 1)) ℂ)
    (degree : Fin m → ℕ), (∀ i, (F i).IsHomogeneous (degree i)) →
    ∃ e : (ℙ ℂ (Fin (n + 1) → ℂ)) ≃ (ℙ ℂ (Fin (n + 1) → ℂ)),
      (∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) (hw : σ ∘ v ≠ 0),
        e (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ (σ ∘ v) hw) ∧
      (∀ (v : Fin (n + 1) → ℂ) (j : Fin (n + 1))
        (f : MvPolynomial (Fin (n + 1)) ℂ) (d : ℕ), v j ≠ 0 → f.IsHomogeneous d →
        MvPolynomial.eval (σ ∘ v) f / (σ (v j)) ^ d =
          σ (MvPolynomial.eval v (MvPolynomial.map σ.symm.toRingHom f) / (v j) ^ d)) ∧
      (∀ p, p ∈ projectiveZeros (fun i => MvPolynomial.map σ.symm.toRingHom (F i)) ↔
        e p ∈ projectiveZeros F) := by
  sorry

end OMA.S_mo_177644
