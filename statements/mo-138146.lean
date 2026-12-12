import Mathlib.RingTheory.Extension.ExtendScalars
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.Basic

/-!
https://mathoverflow.net/questions/138146

Does the cotangent complex preserve an ordinary coequalizer of commutative
algebras? We exhibit counterexamples for both the degreewise and homotopy
interpretations of the coequalizer on the complex side. The obstruction is
already in homological degree one.
-/
namespace OMA.S_mo_138146

open Algebra Polynomial

/-- The universal property of an ordinary coequalizer of commutative algebras. -/
def IsAlgebraCoequalizer {A B D C : Type} [CommRing A] [CommRing B]
    [CommRing D] [CommRing C] [Algebra A B] [Algebra A D] [Algebra A C]
    (f g : B →ₐ[A] D) (q : D →ₐ[A] C) : Prop :=
  q.comp f = q.comp g ∧
    ∀ (T : Type) [CommRing T] [Algebra A T] (h : D →ₐ[A] T),
      h.comp f = h.comp g → ∃! k : C →ₐ[A] T, k.comp q = h

def twoIdeal : Ideal ℤ := Ideal.span {2}

abbrev ModTwo := ℤ ⧸ twoIdeal

/-- The two evaluations at 2 and 0 have ordinary coequalizer ℤ → ℤ/(2).
The termwise coequalizer of their cotangent complexes is zero since the
target complex is zero, but the quotient has nonzero first cotangent homology. -/
def DegreewiseCounterexample : Prop :=
  IsAlgebraCoequalizer (aeval (2 : ℤ)) (aeval (0 : ℤ)) (Ideal.Quotient.mkₐ ℤ twoIdeal) ∧
    Subsingleton (H1Cotangent ℤ ℤ) ∧ Subsingleton Ω[ℤ⁄ℤ] ∧
    Nontrivial (H1Cotangent ℤ ModTwo)

/-- Two identity arrows on ℚ[X] have ordinary coequalizer the identity.
Their homotopy coequalizer on the complex side is the cone of identity
minus identity. Since the polynomial cotangent complex is concentrated
in degree zero, the cone's first homology is the kernel displayed below. -/
def HomotopyCounterexample : Prop :=
  IsAlgebraCoequalizer (AlgHom.id ℚ ℚ[X]) (AlgHom.id ℚ ℚ[X]) (AlgHom.id ℚ ℚ[X]) ∧
    Subsingleton (H1Cotangent ℚ ℚ[X]) ∧
    Nontrivial (LinearMap.ker
      ((LinearMap.id : Ω[ℚ[X]⁄ℚ] →ₗ[ℚ[X]] Ω[ℚ[X]⁄ℚ]) - LinearMap.id))

theorem main : DegreewiseCounterexample ∧ HomotopyCounterexample := by
  sorry

end OMA.S_mo_138146
