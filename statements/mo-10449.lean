import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Artin–Schreier for rings (MathOverflow 10449)

José Capco asks whether a reduced commutative ring admitting a proper finite
total integral closure must be real, and explicitly asks whether even
characteristic zero follows. The statement formulates this latter implication.
A counterexample to it disproves both conclusions. Subrings encode inclusions.

The definitions are Enochs's lifting property and Hochster's tight integral
extension characterization (Pacific J. Math. 32 (1970), pp. 767–769).
https://mathoverflow.net/questions/10449
https://msp.org/pjm/1970/32-3/pjm-v32-n3-p19-s.pdf
-/

namespace OMA.S_mo_10449

universe u

open Function Ideal

/-- Injectivity for integral ring embeddings, in the sense of Enochs. -/
def TotallyIntegrallyClosed (R : Type) [CommRing R] : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] (i : A →+* B),
    Injective i → i.IsIntegral → ∀ f : A →+* R, ∃ g : B →+* R, g.comp i = f

/-- Every nonzero ideal meets the subring nontrivially. -/
def Tight {R : Type} [CommRing R] (L : Subring R) : Prop :=
  ∀ I : Ideal R, I ≠ ⊥ → ∃ z : R, z ∈ I ∧ z ∈ L ∧ z ≠ 0

/-- Integral tight extension with totally integrally closed overring (Hochster). -/
def IsTotalIntegralClosure {R : Type} [CommRing R] (L : Subring R) : Prop :=
  Algebra.IsIntegral L R ∧ Tight L ∧ TotallyIntegrallyClosed.{u} R

theorem main :
    ∀ (K : Type) [CommRing K] (L : Subring K), IsReduced L →
      IsTotalIntegralClosure.{u} L → Module.Finite L K → L ≠ ⊤ → CharZero L := by
  sorry

end OMA.S_mo_10449
