import Mathlib

/-!
# Specialization of a blowup along a family of centers

Source: https://mathoverflow.net/questions/334783
Credit: @treybeathard-jpg

This is the affine Rees-algebra formulation of the source's scheme
question. At a fiber of a smooth base curve the parameter is a
uniformizer. The degree-n comparison kernel is
(I^n ∩ (t))/(t I^n). Injectivity in all sufficiently high degrees
suffices after taking Proj. A flat, regularly embedded center satisfies
the hypothesis on successive graded pieces, by the usual description
of the associated graded algebra as the symmetric algebra of the conormal.

The counterexample is the center in ℙ² over ℂ[t] cut out by
X(X−tZ), XY, Y(Y−tZ). These equations force the center into Z ≠ 0.
On that chart its coordinate module is free of rank three. Its special
ideal is the square of the reduced origin ideal. In the specialized
total Rees algebra the homogeneous defect remains nonzero after
localizing at the degree-one generator corresponding to xy, whereas
it vanishes in the Rees algebra of the special center. This prevents
the canonical comparison of blowups from being an isomorphism.
-/

namespace OMA.S_mo_334783

open MvPolynomial

/-- The degree-n kernel of comparison of Rees algebras over t=0 is zero. -/
def FiberCompatible {S : Type*} [CommRing S] (t : S) (I : Ideal S) (n : ℕ) : Prop :=
  ∀ x ∈ I ^ n, x ∈ Ideal.span ({t} : Set S) → x ∈ Ideal.span ({t} : Set S) * I ^ n

abbrev R := Polynomial ℂ
abbrev Ambient := MvPolynomial (Fin 2) R

noncomputable def par : Ambient := C Polynomial.X
noncomputable def x : Ambient := X 0
noncomputable def y : Ambient := X 1
noncomputable def q₁ : Ambient := x * (x - par)
noncomputable def q₂ : Ambient := x * y
noncomputable def q₃ : Ambient := y * (y - par)
noncomputable def center : Ideal Ambient := Ideal.span ({q₁, q₂, q₃} : Set Ambient)

noncomputable def specialize (a : ℂ) : Ambient →+* MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.map (Polynomial.evalRingHom a)

noncomputable def defect (n : ℕ) : Ambient := (q₁ * q₃ - q₂ ^ 2) * q₂ ^ n

abbrev Q := Ambient ⧸ center

/-- The affine Rees criterion and a free rank-three center in a projective
plane chart whose specialization comparison fails on the q₂-chart. -/
def Answer : Prop :=
  (∀ (S : Type) [CommRing S] [IsDomain S] (t : S) (I : Ideal S), t ≠ 0 →
    (∀ n (a : S), a ∈ I ^ n → t * a ∈ I ^ (n + 1) → a ∈ I ^ (n + 1)) →
    ∀ n, FiberCompatible t I n) ∧
  Nonempty ((Fin 3 → R) ≃ₗ[R] Q) ∧
  Ideal.map (specialize 0) center =
    (Ideal.span ({(X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ), X 1} :
        Set (MvPolynomial (Fin 2) ℂ))) ^ 2 ∧
  ∀ n, defect n ∈ center ^ (n + 2) ∧ specialize 0 (defect n) = 0 ∧
    defect n ∉ Ideal.span ({par} : Set Ambient) * center ^ (n + 2)

theorem main : Answer := by
  sorry

end OMA.S_mo_334783
