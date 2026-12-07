import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# How general are Gröbner degenerations?

Source: https://mathoverflow.net/questions/353119

Let `R = ℂ[x₁, …, xₙ, t]` and `R₀ = ℂ[x₁, …, xₙ]`. An ideal `I ⊆ R` defines a *flat family* if:
1. `I` is homogeneous in the variables `x₁, …, xₙ` (with `t` of degree `0`);
2. `I` is a radical ideal;
3. denoting by `I(c) ⊆ R₀` the ideal obtained from `I` by setting `t = c`, the `ℂ`-algebras
   `R₀ ⧸ I(c)` are pairwise isomorphic for all `c ≠ 0`; and
4. `R ⧸ I` is a flat `ℂ[t]`-module via `ℂ[t] ↪ R ↠ R ⧸ I`.

Given a homogeneous ideal `I₁ ⊆ R₀` and a radical initial ideal `I₀ ⊆ R₀` of `I₁` with respect to
some monomial order or grading (weight vector) on `R₀`, the associated flat family with `I(1) = I₁`,
`R₀ ⧸ I(c) ≃ R₀ ⧸ I₁` for `c ≠ 0`, and `I(0) = I₀` is called a *Gröbner family*.

This formalizes Question 1: is there an example of a flat family that is not (at least fiberwise)
isomorphic to a Gröbner family?
-/

namespace OMA.S_mo_353119

open scoped BigOperators

/-- The polynomial ring `R₀ = ℂ[x₁, …, xₙ]`. -/
abbrev BaseRing (n : ℕ) : Type := MvPolynomial (Fin n) ℂ

/-- The polynomial ring `R = ℂ[x₁, …, xₙ, t]`, where `some i` represents `xᵢ` and `none`
represents `t`. -/
abbrev FamRing (n : ℕ) : Type := MvPolynomial (Option (Fin n)) ℂ

/-- Total degree of a monomial in `ℂ[x₁, …, xₙ, t]` with respect to `x₁, …, xₙ` only. -/
def xDegree {n : ℕ} (s : Option (Fin n) →₀ ℕ) : ℕ :=
  ∑ i : Fin n, s (some i)

/-- The homogeneous component of `f ∈ ℂ[x₁, …, xₙ, t]` of total degree `d` in `x₁, …, xₙ`. -/
noncomputable def xHomogeneousComponent {n : ℕ} (d : ℕ) (f : FamRing n) : FamRing n :=
  ∑ s ∈ f.support.filter (fun s => xDegree s = d),
    MvPolynomial.monomial s (MvPolynomial.coeff s f)

/-- An ideal `I ⊆ ℂ[x₁, …, xₙ, t]` is homogeneous in `x₁, …, xₙ` (not `t`) if it is closed under
taking `x`-homogeneous components. -/
def IsXHomogeneous {n : ℕ} (I : Ideal (FamRing n)) : Prop :=
  ∀ f ∈ I, ∀ d : ℕ, xHomogeneousComponent d f ∈ I

/-- An ideal `I₁ ⊆ ℂ[x₁, …, xₙ]` is homogeneous in the standard total-degree grading. -/
def IsHomogeneousIdeal {n : ℕ} (I₁ : Ideal (BaseRing n)) : Prop :=
  ∀ f ∈ I₁, ∀ d : ℕ, MvPolynomial.homogeneousComponent d f ∈ I₁

/-- Evaluation `ℂ[x₁, …, xₙ, t] →ₐ[ℂ] ℂ[x₁, …, xₙ]` setting `t = c` and fixing each `xᵢ`. -/
noncomputable def evalT {n : ℕ} (c : ℂ) : FamRing n →ₐ[ℂ] BaseRing n :=
  MvPolynomial.aeval (fun v : Option (Fin n) => Option.casesOn v (MvPolynomial.C c) MvPolynomial.X)

/-- The fiber ideal `I(c) ⊆ ℂ[x₁, …, xₙ]` obtained from `I` by setting `t = c`. -/
noncomputable def fiberIdeal {n : ℕ} (I : Ideal (FamRing n)) (c : ℂ) : Ideal (BaseRing n) :=
  Ideal.map (evalT c).toRingHom I

/-- The canonical embedding `ℂ[t] →ₐ[ℂ] ℂ[x₁, …, xₙ, t]` sending `t` to `X none`. -/
noncomputable def tEmbed (n : ℕ) : Polynomial ℂ →ₐ[ℂ] FamRing n :=
  Polynomial.aeval (MvPolynomial.X none)

/-- An ideal `I ⊆ ℂ[x₁, …, xₙ, t]` is a flat family if it is homogeneous in `x₁, …, xₙ`, radical,
has pairwise isomorphic `ℂ`-algebra fibers `R₀ ⧸ I(c)` for all `c ≠ 0`, and `R ⧸ I` is flat as a
`ℂ[t]`-module via `ℂ[t] ↪ R ↠ R ⧸ I`. -/
def IsFlatFamily (n : ℕ) (I : Ideal (FamRing n)) : Prop :=
  IsXHomogeneous I ∧
  I.IsRadical ∧
  (∀ c₁ c₂ : ℂ, c₁ ≠ 0 → c₂ ≠ 0 →
    Nonempty ((BaseRing n ⧸ fiberIdeal I c₁) ≃ₐ[ℂ] (BaseRing n ⧸ fiberIdeal I c₂))) ∧
  (letI : Algebra (Polynomial ℂ) (FamRing n ⧸ I) :=
    ((Ideal.Quotient.mk I).comp (tEmbed n).toRingHom).toAlgebra
   Module.Flat (Polynomial ℂ) (FamRing n ⧸ I))

/-- The initial ideal of `I₁ ⊆ ℂ[x₁, …, xₙ]` with respect to a monomial order `ord`. -/
noncomputable def monomialInitialIdeal {n : ℕ} (ord : MonomialOrder.{0, 0} (Fin n))
    (I₁ : Ideal (BaseRing n)) : Ideal (BaseRing n) :=
  Ideal.span {g : BaseRing n |
    ∃ f ∈ I₁, f ≠ 0 ∧ g = MvPolynomial.monomial (ord.degree f) (ord.leadingCoeff f)}

/-- The weight of a monomial in `ℂ[x₁, …, xₙ]` under a weight vector `w : Fin n → ℤ`. -/
def monomialWeight {n : ℕ} (w : Fin n → ℤ) (s : Fin n →₀ ℕ) : ℤ :=
  ∑ i : Fin n, (s i : ℤ) * w i

/-- The maximum `w`-weight among monomials in the support of `f` (or `0` if `f = 0`). -/
noncomputable def maxWeight {n : ℕ} (w : Fin n → ℤ) (f : BaseRing n) : ℤ :=
  WithBot.unbotD 0 ((f.support.image (monomialWeight w)).max)

/-- The initial form of `f ∈ ℂ[x₁, …, xₙ]` with respect to a grading `w : Fin n → ℤ`. -/
noncomputable def weightInitialForm {n : ℕ} (w : Fin n → ℤ) (f : BaseRing n) : BaseRing n :=
  ∑ s ∈ f.support.filter (fun s => monomialWeight w s = maxWeight w f),
    MvPolynomial.monomial s (MvPolynomial.coeff s f)

/-- The initial ideal of `I₁ ⊆ ℂ[x₁, …, xₙ]` with respect to a grading `w : Fin n → ℤ` (covering
both maximum-weight and minimum-weight conventions via `w ↦ -w`). -/
noncomputable def weightInitialIdeal {n : ℕ} (w : Fin n → ℤ)
    (I₁ : Ideal (BaseRing n)) : Ideal (BaseRing n) :=
  Ideal.span {g : BaseRing n | ∃ f ∈ I₁, f ≠ 0 ∧ g = weightInitialForm w f}

/-- `I₀` is an initial ideal of `I₁` with respect to some monomial order or `ℤ`-grading on `R₀`. -/
def IsInitialIdeal {n : ℕ} (I₁ I₀ : Ideal (BaseRing n)) : Prop :=
  (∃ ord : MonomialOrder.{0, 0} (Fin n), I₀ = monomialInitialIdeal ord I₁) ∨
  (∃ w : Fin n → ℤ, I₀ = weightInitialIdeal w I₁)

/-- A flat family `J ⊆ ℂ[x₁, …, xₙ, t]` is a Gröbner family if `J(1)` is a homogeneous ideal and
`J(0)` is a radical initial ideal of `J(1)` with respect to some monomial order or `ℤ`-grading on
`ℂ[x₁, …, xₙ]`. -/
def IsGroebnerFamily (n : ℕ) (J : Ideal (FamRing n)) : Prop :=
  IsFlatFamily n J ∧
  IsHomogeneousIdeal (fiberIdeal J 1) ∧
  (fiberIdeal J 0).IsRadical ∧
  IsInitialIdeal (fiberIdeal J 1) (fiberIdeal J 0)

/-- Two flat families `I` and `J` are fiberwise isomorphic if their fiber `ℂ`-algebras at `t = c`
are isomorphic for every `c ∈ ℂ`. -/
def IsFiberwiseIsomorphic {n m : ℕ} (I : Ideal (FamRing n)) (J : Ideal (FamRing m)) : Prop :=
  ∀ c : ℂ, Nonempty ((BaseRing n ⧸ fiberIdeal I c) ≃ₐ[ℂ] (BaseRing m ⧸ fiberIdeal J c))

/-- There exists a flat family that is not fiberwise isomorphic to any Gröbner family. -/
theorem main :
    ∃ (n : ℕ) (I : Ideal (FamRing n)),
      IsFlatFamily n I ∧
      ¬ ∃ (m : ℕ) (J : Ideal (FamRing m)),
        IsGroebnerFamily m J ∧ IsFiberwiseIsomorphic I J := by
  sorry

end OMA.S_mo_353119
