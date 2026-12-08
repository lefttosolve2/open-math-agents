import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# An elementary question in singularities

Source: https://mathoverflow.net/questions/60373

Given `n ≥ 1` and `n` quasihomogeneous polynomials `f₁, …, fₙ ∈ ℂ[x₁, …, xₙ]` such that the
quotient `ℂ[x₁, …, xₙ] / (f₁, …, fₙ)` is a finite-dimensional local Artin `ℂ`-algebra
concentrated at the origin, and given a positive integer `d`, does there exist a polynomial
`p ∈ ℂ[y₁, …, yₙ]` whose lowest-order terms have total degree at least `d` such that
`f̃(x, y) = (∑ᵢ fᵢ(x) yᵢ) + p(y) ∈ ℂ[x₁, …, xₙ, y₁, …, yₙ]` has only isolated singularities
(isolated critical points in `ℂ²ⁿ`, where all `2n` partial derivatives vanish simultaneously)?

The problem notes that the tuple `(f₁, …, fₙ)` may be taken quasihomogeneous and asks in
particular whether such a `p` exists for `d > 1`; `main` states the problem for every positive
integer `d ≥ 1` (including every `d > 1`), with `p` required to be nonzero so its lowest-order
terms genuinely have total degree at least `d`.
-/

namespace OMA.S_mo_60373

/-- A tuple of polynomials `f₁, …, fₙ ∈ ℂ[x₁, …, xₙ]` is quasihomogeneous if there exist positive
integer weights on the variables under which each `fᵢ` is weighted homogeneous. -/
def IsQuasihomogeneous {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ w : Fin n → ℕ, (∀ j : Fin n, 0 < w j) ∧
    ∃ deg : Fin n → ℕ, ∀ i : Fin n, (f i).IsWeightedHomogeneous w (deg i)

/-- The maximal ideal `(x₁, …, xₙ)` of the origin in `ℂ[x₁, …, xₙ]`. -/
noncomputable def originIdeal (n : ℕ) : Ideal (MvPolynomial (Fin n) ℂ) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℂ))

/-- The quotient `ℂ[x₁, …, xₙ] / (f₁, …, fₙ)` is a finite-dimensional local Artin `ℂ`-algebra
concentrated at the origin (its unique maximal ideal is the image of `(x₁, …, xₙ)`). -/
def IsFiniteDimLocalArtinAtOrigin {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  let I : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range f)
  Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ I) ∧
    IsArtinianRing (MvPolynomial (Fin n) ℂ ⧸ I) ∧
    ∃ hL : IsLocalRing (MvPolynomial (Fin n) ℂ ⧸ I),
      Ideal.map (Ideal.Quotient.mk I) (originIdeal n) =
        @IsLocalRing.maximalIdeal (MvPolynomial (Fin n) ℂ ⧸ I) _ hL

/-- A polynomial `p ∈ ℂ[y₁, …, yₙ]` is nonzero and all of its nonzero terms have total degree
at least `d`. -/
def HasMinTotalDegree {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (d : ℕ) : Prop :=
  p ≠ 0 ∧ ∀ m ∈ p.support, d ≤ m.sum (fun _ e => e)

/-- The polynomial `f̃(x, y) = (∑ᵢ fᵢ(x) yᵢ) + p(y)` in `ℂ[x₁, …, xₙ, y₁, …, yₙ]`, with
`Sum.inl j` indexing `xⱼ` and `Sum.inr i` indexing `yᵢ`. -/
noncomputable def deformedPotential {n : ℕ}
    (f : Fin n → MvPolynomial (Fin n) ℂ) (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  (∑ i : Fin n, MvPolynomial.rename Sum.inl (f i) * MvPolynomial.X (Sum.inr i)) +
    MvPolynomial.rename Sum.inr p

/-- A critical point (singularity) of `g ∈ ℂ[x₁, …, xₙ, y₁, …, yₙ]` is a point `z ∈ ℂ²ⁿ` at
which all `2n` partial derivatives of `g` vanish simultaneously. -/
def IsCriticalPoint {n : ℕ} (g : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (z : Fin n ⊕ Fin n → ℂ) : Prop :=
  ∀ v : Fin n ⊕ Fin n, MvPolynomial.eval z (MvPolynomial.pderiv v g) = 0

/-- A polynomial `g ∈ ℂ[x₁, …, xₙ, y₁, …, yₙ]` has only isolated singularities if every critical
point of `g` admits an open neighborhood in `ℂ²ⁿ` containing no other critical point of `g`. -/
def HasOnlyIsolatedSingularities {n : ℕ} (g : MvPolynomial (Fin n ⊕ Fin n) ℂ) : Prop :=
  ∀ z : Fin n ⊕ Fin n → ℂ, IsCriticalPoint g z →
    ∃ U : Set (Fin n ⊕ Fin n → ℂ), IsOpen U ∧ z ∈ U ∧
      ∀ w ∈ U, IsCriticalPoint g w → w = z

/-- For every `n ≥ 1`, every quasihomogeneous tuple `f₁, …, fₙ ∈ ℂ[x₁, …, xₙ]` whose quotient
`ℂ[x₁, …, xₙ] / (f₁, …, fₙ)` is a finite-dimensional local Artin `ℂ`-algebra concentrated at the
origin, and every integer `d ≥ 1`, there exists a nonzero polynomial `p ∈ ℂ[y₁, …, yₙ]` whose
lowest-order terms have total degree at least `d` such that `f̃(x, y) = (∑ᵢ fᵢ(x) yᵢ) + p(y)` has
only isolated singularities in `ℂ²ⁿ`. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (f : Fin n → MvPolynomial (Fin n) ℂ),
      IsQuasihomogeneous f →
      IsFiniteDimLocalArtinAtOrigin f →
      ∀ (d : ℕ), 1 ≤ d →
        ∃ p : MvPolynomial (Fin n) ℂ,
          HasMinTotalDegree p d ∧
          HasOnlyIsolatedSingularities (deformedPotential f p) := by
  sorry

end OMA.S_mo_60373
