import Mathlib

/-!
# Grassmannian containing tangent variety of a curve

Source: https://mathoverflow.net/questions/465987
Credit: @Dmitri Panov / MO 465987

Over `k = ℂ`, we embed the Grassmannian `G(2, 4)` of lines in `ℙ³` via Plücker coordinates
into `ℙ⁵`, identifying `G(2, 4)` with the 4-dimensional Plücker quadric `Q⁴ ⊂ ℙ⁵`.
For any algebraic curve `C' ⊂ ℙ³` (formalized purely algebraically both via a `ℂ`-derivation
`D` on an integral curve coordinate algebra `A` and via 2nd-order infinitesimal curve jets
over `ℂ`), the curve `C ⊂ G(2, 4)` of tangent lines to `C'` has its projective tangent variety
`TC` (the Zariski closure of the union of projective tangent lines to `C`) contained in `Q⁴`.
-/

namespace OMA.S_mo_465987

/-- Projective 3-space over `ℂ`. -/
abbrev P3 := Projectivization ℂ (Fin 4 → ℂ)

/-- Projective 5-space over `ℂ`. -/
abbrev P5 := Projectivization ℂ (Fin 6 → ℂ)

/-- The Grassmannian `G(2, 4)` of 2-dimensional subspaces of `ℂ⁴` (lines in `ℙ³`). -/
abbrev Grassmannian24 : Type :=
  { W : Submodule ℂ (Fin 4 → ℂ) // Module.finrank ℂ W = 2 }

/-- The Plücker bivector of two vectors `v, w` in `R⁴` in `R⁶`, ordered
`(p₀₁, p₀₂, p₀₃, p₁₂, p₁₃, p₂₃)`. -/
def pluckerVec {R : Type*} [CommRing R] (v w : Fin 4 → R) : Fin 6 → R :=
  ![v 0 * w 1 - v 1 * w 0,
    v 0 * w 2 - v 2 * w 0,
    v 0 * w 3 - v 3 * w 0,
    v 1 * w 2 - v 2 * w 1,
    v 1 * w 3 - v 3 * w 1,
    v 2 * w 3 - v 3 * w 2]

/-- The Plücker quadric equation `p₀₁ p₂₃ - p₀₂ p₁₃ + p₀₃ p₁₂` as a homogeneous degree-2
polynomial in `ℂ[X₀, ..., X₅]`. -/
noncomputable def pluckerQuadricPoly : MvPolynomial (Fin 6) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 5 -
    MvPolynomial.X 1 * MvPolynomial.X 4 +
    MvPolynomial.X 2 * MvPolynomial.X 3

/-- The 4-dimensional Plücker quadric `Q⁴ ⊂ ℙ⁵`. -/
def PluckerQuadric : Set P5 :=
  { q : P5 | MvPolynomial.eval q.rep pluckerQuadricPoly = 0 }

/-- The projective Zariski closure of a subset `S ⊆ ℙ⁵`, consisting of all points `q` where
every homogeneous polynomial vanishing on the affine cone over `S` vanishes. -/
def zariskiClosure (S : Set P5) : Set P5 :=
  { q : P5 |
    ∀ (d : ℕ) (f : MvPolynomial (Fin 6) ℂ), f.IsHomogeneous d →
      (∀ (u : Fin 6 → ℂ) (hu : u ≠ 0),
        Projectivization.mk ℂ u hu ∈ S → MvPolynomial.eval u f = 0) →
      ∀ (w : Fin 6 → ℂ) (hw : w ≠ 0),
        Projectivization.mk ℂ w hw = q → MvPolynomial.eval w f = 0 }

/-- Evaluation of a vector in `A⁴` at a `ℂ`-algebra point `x : A →ₐ[ℂ] ℂ`. -/
def evalVec {A : Type*} [CommRing A] [Algebra ℂ A] (x : A →ₐ[ℂ] ℂ)
    (v : Fin 4 → A) : Fin 4 → ℂ :=
  fun i => x (v i)

/-- The projective tangent line to the Plücker curve `γ(t) = pluckerVec v (D ∘ v)` at a
smooth point `x : A →ₐ[ℂ] ℂ` of a differential curve algebra `(A, D)`. -/
def tangentLineAt {A : Type*} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    (v : Fin 4 → A) (x : A →ₐ[ℂ] ℂ) : Set P5 :=
  { q : P5 |
    ∃ (a b : ℂ) (h : a • (fun j => x (pluckerVec v (fun i => D (v i)) j)) +
        b • (fun j => x (D (pluckerVec v (fun i => D (v i)) j))) ≠ 0),
      Projectivization.mk ℂ
        (a • (fun j => x (pluckerVec v (fun i => D (v i)) j)) +
          b • (fun j => x (D (pluckerVec v (fun i => D (v i)) j)))) h = q }

/-- The tangential variety `TC ⊂ ℙ⁵` of the tangent-line curve `C` associated to a curve
`(A, D, v)` in `ℙ³`, defined as the Zariski closure of the union of projective tangent lines
over all smooth points `x` where `v(x)` and `(Dv)(x)` span a line in `ℙ³`. -/
def tangentVarietyDeriv {A : Type*} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    (v : Fin 4 → A) : Set P5 :=
  zariskiClosure
    (⋃ (x : A →ₐ[ℂ] ℂ)
      (_hx : LinearIndependent ℂ ![evalVec x v, evalVec x (fun i => D (v i))]),
      tangentLineAt D v x)

/-- For a 2nd-order infinitesimal jet `v₀ + t v₁ + t² v₂` of a curve in `ℙ³` (with `v₀, v₁`
linearly independent), the Plücker tangent-line jet `γ(t) = (v₀ + t v₁) ∧ (v₁ + 2 t v₂) mod t²`
has tangent line spanned by `v₀ ∧ v₁` and `2 (v₀ ∧ v₂)`. -/
def tangentLineJet (v₀ v₁ v₂ : Fin 4 → ℂ) : Set P5 :=
  { q : P5 |
    ∃ (a b : ℂ) (h : a • pluckerVec v₀ v₁ + b • ((2 : ℂ) • pluckerVec v₀ v₂) ≠ 0),
      Projectivization.mk ℂ (a • pluckerVec v₀ v₁ + b • ((2 : ℂ) • pluckerVec v₀ v₂)) h = q }

/-- Main theorem:
1. The Plücker map identifies `G(2, 4)` bijectively with the quadric `Q⁴ ⊂ ℙ⁵`.
2. For any algebraic curve in `ℙ³` given by a `ℂ`-derivation `D` on a commutative `ℂ`-algebra `A`
   and homogeneous coordinate lift `v : Fin 4 → A`, the tangent-line curve `C` lies in `Q⁴` and
   its projective tangential variety `TC` is contained in `Q⁴`.
3. Purely algebraically for any 2nd-order jet `(v₀, v₁, v₂)` in `ℂ⁴` (equivalently any
   `α`-plane `{ [v₀ ∧ w] }`), the tangent line `tangentLineJet v₀ v₁ v₂` and its Zariski closure
   are contained in `Q⁴`. -/
theorem main :
    (∃ Φ : Grassmannian24 → PluckerQuadric,
      Function.Bijective Φ ∧
      ∀ (W : Grassmannian24) (v w : Fin 4 → ℂ),
        Submodule.span ℂ {v, w} = W.1 → LinearIndependent ℂ ![v, w] →
        ∃ (hne : pluckerVec v w ≠ 0),
          (Φ W).1 = Projectivization.mk ℂ (pluckerVec v w) hne) ∧
    (∀ (A : Type) [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (v : Fin 4 → A),
      tangentVarietyDeriv D v ⊆ PluckerQuadric) ∧
    (∀ (v₀ v₁ v₂ : Fin 4 → ℂ),
      LinearIndependent ℂ ![v₀, v₁] →
      zariskiClosure (tangentLineJet v₀ v₁ v₂) ⊆ PluckerQuadric) := by
  sorry

end OMA.S_mo_465987
