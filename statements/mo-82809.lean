import Mathlib

/-!
# Torsion points of CM elliptic curves

Source: https://mathoverflow.net/questions/82809
Credit: @bufoproover

Let K be an imaginary quadratic field and let f be a nonzero integral ideal of
its ring of integers O_K, stable under complex conjugation. Assume that the
only unit of O_K congruent to 1 modulo f is 1. The complex torus ℂ/f has CM by
O_K, and the class of 1 is primitive f-torsion: its annihilator in O_K is f.
There is a pair (E, α) over the ray class field K(f) whose complexification
is isomorphic to (ℂ/f, [1]), unique up to unique isomorphism. The question
asks whether the pair, not just its underlying curve, has a model over
K(f)⁺ = K(f) ∩ ℝ. The statement gives the affirmative answer.

The fields are embedded in ℂ, and f is viewed as a lattice through the
embedding of O_K. The modulus is the finite ideal f, with no infinite part.
The ray class field is specified by its splitting characterization: it is
finite abelian and unramified outside f, and a nonzero prime ideal coprime to f
splits completely exactly when it has a generator congruent to 1 modulo f.

The marked complex torus is represented by its short Weierstrass equation
with coordinates ℘(z) and ℘′(z)/2 for the lattice f. The marked point has
z = 1, which is outside the lattice by the unit hypothesis. The CM and
primitivity of the given pair are encoded by its marked complex isomorphism
with this model. A solution is a nonsingular Weierstrass curve with a rational
marked point over K(f)⁺, together with an isomorphism over K(f) from its base
change to the given pair, preserving both the origin and the marked point.
There is no requirement that all CM endomorphisms be defined over K(f)⁺.
-/

namespace OMA.S_mo_82809

open NumberField

noncomputable def realSubfield : Subfield ℂ :=
  Complex.ofRealHom.fieldRange

def idealLattice {K : Subfield ℂ} (f : Ideal (RingOfIntegers K)) : Set ℂ :=
  (K.subtype.comp (algebraMap (RingOfIntegers K) K)) '' (f : Set (RingOfIntegers K))

def IsRayClassField (K L : Subfield ℂ) [NumberField K] [NumberField L]
    (h : K ≤ L) (f : Ideal (RingOfIntegers K)) : Prop :=
  letI : Algebra K L := (Subfield.inclusion h).toAlgebra
  FiniteDimensional K L ∧ IsGalois K L ∧
    (∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) ∧
    ∀ p : Ideal (RingOfIntegers K), p.IsPrime → p ≠ ⊥ → p ⊔ f = ⊤ →
      (∀ (q : Ideal (RingOfIntegers L)) [q.IsPrime],
        Ideal.under (RingOfIntegers K) q = p →
          q.ramificationIdx (RingOfIntegers K) = 1) ∧
      ((∀ (q : Ideal (RingOfIntegers L)) [q.IsPrime],
        Ideal.under (RingOfIntegers K) q = p → Ideal.absNorm q = Ideal.absNorm p) ↔
        ∃ a : RingOfIntegers K, Ideal.span {a} = p ∧ a - 1 ∈ f)

def MarkedIsomorphic {F : Type*} [Field F]
    (A : WeierstrassCurve F) (x y : F)
    (B : WeierstrassCurve F) (X Y : F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F,
    C • A = B ∧
    x = (C.u : F) ^ 2 * X + C.r ∧
    y = (C.u : F) ^ 3 * Y + (C.u : F) ^ 2 * C.s * X + C.t

def IsMarkedTorusModel (Λ : Set ℂ) (E : WeierstrassCurve ℂ) (x y : ℂ) : Prop :=
  ∃ (P : PeriodPair) (A : WeierstrassCurve ℂ),
    (P.lattice : Set ℂ) = Λ ∧ A.IsElliptic ∧ A.IsShortNF ∧
    (∀ z : ℂ, z ∉ P.lattice →
      A.toAffine.Equation (P.weierstrassP z) (P.derivWeierstrassP z / 2)) ∧
    MarkedIsomorphic A (P.weierstrassP 1) (P.derivWeierstrassP 1 / 2) E x y

theorem main :
    ∀ (K L : Subfield ℂ) [NumberField K] [NumberField L] (h : K ≤ L),
      Module.finrank ℚ K = 2 → ¬ K ≤ realSubfield →
      ∀ f : Ideal (RingOfIntegers K), f ≠ ⊥ →
        (∀ z : ℂ, z ∈ idealLattice f → star z ∈ idealLattice f) →
        (∀ u : (RingOfIntegers K)ˣ, (u : RingOfIntegers K) - 1 ∈ f → u = 1) →
        IsRayClassField K L h f →
        ∀ (E : WeierstrassCurve L) (x y : L),
          E.IsElliptic → E.toAffine.Nonsingular x y →
          IsMarkedTorusModel (idealLattice f) (E.map L.subtype) (x : ℂ) (y : ℂ) →
          let Lplus := L ⊓ realSubfield
          let i : Lplus →+* L := Subfield.inclusion inf_le_left
          ∃ (E₀ : WeierstrassCurve Lplus) (x₀ y₀ : Lplus),
            E₀.IsElliptic ∧ E₀.toAffine.Nonsingular x₀ y₀ ∧
              MarkedIsomorphic (E₀.map i) (i x₀) (i y₀) E x y := by
  sorry

end OMA.S_mo_82809
