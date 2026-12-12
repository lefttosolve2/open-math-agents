import Mathlib

/-!
# Path spaces vs arc spaces, Question 3

Lozio
Source https://mathoverflow.net/questions/416961 by user178246.
Z. M. suggests the tangent bundle in a comment on Question 3.
We give a valuative obstruction valid at every positive jet order and
for any projective equations admitting a nonzero projective tangent.

Use homogeneous coordinates on projective (n−1)-space. On a local
ℂ-algebra A, the ring A[X]/X^(m+1) is again local. A projective point
over it has a tuple of coordinates, at least one with invertible constant
coefficient. The defining equations must vanish modulo X^(m+1).
Equality is vanishing of the two-row minors modulo that power, since a
unit pivot identifies two representatives up to unit scaling. We keep
polynomial representatives, allowing harmless higher terms.

The first conclusion is an unconditional failed extension test for the
smooth projective line (two coordinates, no equations). The second
conclusion is nonproperness in Mathlib for any representing scheme with a
nontrivial tangent as above. As in the question, we specify a jet scheme
by its functor of points. Only its restriction to local test algebras is
needed. The representation condition requires all points to be obtained
and specifies exactly when two tuples give the same point after base
change, for arbitrary algebra maps including passage to fraction fields.

See the valuative criterion, Stacks Project, Tag 0BX4.
-/

namespace OMA.S_mo_416961
open AlgebraicGeometry CategoryTheory Polynomial
noncomputable section

abbrev R := PowerSeries ℂ
abbrev K := FractionRing R
abbrev Equations (n : ℕ) := Set (MvPolynomial (Fin n) ℂ)
variable {n : ℕ}

def evaluate {A : Type} [CommRing A] [Algebra ℂ A] (z : Fin n → A[X]) :=
  MvPolynomial.eval₂Hom (C.comp (algebraMap ℂ A)) z

def Jet (E : Equations n) (m : ℕ) (A : Type) [CommRing A] [Algebra ℂ A] :=
  {z : Fin n → A[X] //
    (∃ i, IsUnit ((z i).coeff 0)) ∧ ∀ F ∈ E, X^(m+1) ∣ evaluate z F}

def sameAfter {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (m : ℕ) (u : Fin n → A[X]) (v : Fin n → B[X]) : Prop :=
  ∀ i j, X^(m+1) ∣ v i * (u j).map φ - v j * (u i).map φ

def tangent (E : Equations n) : Prop :=
  ∃ p v : Fin n → ℂ,
    (∃ i j, p i * v j ≠ p j * v i) ∧
    ∀ F ∈ E, X^2 ∣ evaluate (fun i => C (p i) + C (v i) * X) F

def obstruction (E : Equations n) (m : ℕ) : Prop :=
  ∃ w : Jet E m K, ∀ z : Jet E m R,
    ¬ sameAfter (algebraMap R K) m z.val w.val

abbrev Base := Spec (CommRingCat.of ℂ)

abbrev Pt {S : Scheme.{0}} (π : S ⟶ Base) (A : Type) [CommRing A] [Algebra ℂ A] :=
  {j : Spec (CommRingCat.of A) ⟶ S //
    j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℂ A))}

def represents {S : Scheme.{0}} (π : S ⟶ Base) (E : Equations n) (m : ℕ) : Prop :=
  ∃ e : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [IsLocalRing A], Jet E m A → Pt π A,
    (∀ (A : Type) [CommRing A] [Algebra ℂ A] [IsLocalRing A], Function.Surjective (e A)) ∧
    ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [IsLocalRing A]
        [CommRing B] [Algebra ℂ B] [IsLocalRing B] (φ : A →ₐ[ℂ] B)
        (z : Jet E m A) (w : Jet E m B),
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (e A z).val = (e B w).val ↔
        sameAfter φ.toRingHom m z.val w.val

theorem main : ∀ m : ℕ, 0 < m →
    obstruction (∅ : Equations 2) m ∧
    (∀ (d : ℕ) (E : Equations d), (∀ F ∈ E, ∃ k, F.IsHomogeneous k) → tangent E →
      obstruction E m ∧
      ∀ (S : Scheme.{0}) (π : S ⟶ Base), represents π E m → ¬ IsProper π) := by
  sorry

end
end OMA.S_mo_416961

