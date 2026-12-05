import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Geometric irreducibility of the fibre product of geometrically irreducible curves

Source: https://mathoverflow.net/questions/325648

The question asks whether an irreducible fibre product of geometrically irreducible normal
curves over a field must be geometrically irreducible, even if both morphisms to the base
curve are étale. We state the existence of a counterexample among affine curves. The affine
formulation uses the spectrum of the tensor product for the fibre product. Geometric
irreducibility means irreducibility after every field extension.
-/

open scoped TensorProduct

namespace OMA.S_mo_325648

def GeometricallyIrreducible (k A : Type) [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K], IrreducibleSpace (PrimeSpectrum (K ⊗[k] A))

def NormalCurve (k A : Type) [Field k] [CommRing A] [Algebra k A] : Prop :=
  IsDomain A ∧ IsIntegrallyClosed A ∧ Algebra.FiniteType k A ∧ ringKrullDim A = 1 ∧
    GeometricallyIrreducible k A

theorem main :
    ∃ (k A B C : Type) (_ : Field k) (_ : CommRing A) (_ : CommRing B) (_ : CommRing C)
      (_ : Algebra k A) (_ : Algebra k B) (_ : Algebra k C)
      (_ : Algebra A B) (_ : Algebra A C)
      (_ : IsScalarTower k A B) (_ : IsScalarTower k A C),
      NormalCurve k A ∧ NormalCurve k B ∧ NormalCurve k C ∧
      Algebra.Etale A B ∧ Algebra.Etale A C ∧
      IrreducibleSpace (PrimeSpectrum (B ⊗[A] C)) ∧
      ¬ GeometricallyIrreducible k (B ⊗[A] C) := by
  sorry

end OMA.S_mo_325648
