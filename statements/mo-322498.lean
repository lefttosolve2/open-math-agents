import Mathlib

/-!
# Can we move curves which are members of very ample systems?

Source: https://mathoverflow.net/questions/322498
Credit: @bufoproover

Let `C` be the class of the section of self-intersection −2 on the complex
Hirzebruch surface `𝔽₂`, and let `F` be the fiber class. The system `|2C + 5F|`
is very ample, whereas `|C + 2F|` is not. The curves generically meet at five
points. Can one choose an irreducible member `D` of `|2C + 5F|` and an
irreducible member `S` of `|C + 2F|` that meet at just one point, with
intersection multiplicity five, without changing their genera or
self-intersections? Both members are taken smooth, so their genera and
self-intersections are those of the smooth members of the given classes.
Neither `S` nor the point of intersection is prescribed. ([mathoverflow.net](https://mathoverflow.net/questions/322498/can-we-move-curves-which-are-members-of-very-ample-systems))

We use Cox coordinates `x₀, x₁, u, v`, indexed by `0, 1, 2, 3`, for
`𝔽₂ = ℙ(𝒪 ⊕ 𝒪(2))`. Both coordinate pairs `(x₀, x₁)` and `(u, v)` must be
nonzero. The two scalings act by
`(x₀, x₁, u, v) ↦ (λ x₀, λ x₁, μ u, λ² μ v)`.
The divisor `u = 0` is the negative section, and a fiber is cut out by a
linear form in `x₀, x₁`. Thus Cox weight `(a, b)` gives the complete
linear system `|aC + bF|`. Irreducibility of a Cox equation expresses
integrality of its divisor. Smoothness is tested on all four affine charts:
for `i, j ∈ {0, 1}`, set base coordinate `i` and fiber coordinate `j` to
one, and use the two remaining coordinates in base-then-fiber order.
([arxiv.org](https://arxiv.org/pdf/1801.08407.pdf))

Every irreducible member `S` of `|C + 2F|` has equation `q u + b v = 0`,
where `q` is a binary quadratic form and `b` is a nonzero complex scalar.
Indeed, when `b = 0` the equation gives the negative section together with
fibers. When `b ≠ 0`, it gives a smooth section isomorphic to the base.
Substituting `u = b` and `v = −q` into the equation of `D` restricts it to
this section as a binary quintic. The scheme-theoretic intersection is
exactly the divisor `5p` on `S` if and only if that quintic is a nonzero
scalar times the fifth power of a nonzero linear form. The zero of that
linear form represents `p` and may be any point of the projective base.
-/

namespace OMA.S_mo_322498

abbrev BinaryPoly := MvPolynomial (Fin 2) ℂ

abbrev CoxPoly := MvPolynomial (Fin 4) ℂ

def coxWeight : Fin 4 → ℕ × ℕ :=
  ![(0, 1), (0, 1), (1, 0), (1, 2)]

noncomputable def chartEquation (d : CoxPoly) (i j : Fin 2) : BinaryPoly :=
  MvPolynomial.eval₂ (MvPolynomial.C : ℂ →+* BinaryPoly)
    ![(if i = 0 then 1 else MvPolynomial.X 0),
      (if i = 1 then 1 else MvPolynomial.X 0),
      (if j = 0 then 1 else MvPolynomial.X 1),
      (if j = 1 then 1 else MvPolynomial.X 1)] d

def smoothInCharts (d : CoxPoly) : Prop :=
  ∀ (i j : Fin 2) (z : Fin 2 → ℂ),
    let h := chartEquation d i j
    MvPolynomial.eval z h = 0 →
      MvPolynomial.eval z (MvPolynomial.pderiv 0 h) ≠ 0 ∨
      MvPolynomial.eval z (MvPolynomial.pderiv 1 h) ≠ 0

noncomputable def restrictToSection (d : CoxPoly) (q : BinaryPoly) (b : ℂ) :
    BinaryPoly :=
  MvPolynomial.eval₂ (MvPolynomial.C : ℂ →+* BinaryPoly)
    ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.C b, -q] d

theorem main :
    ∃ (d : CoxPoly) (q : BinaryPoly) (b : ℂ) (ℓ : BinaryPoly) (c : ℂ),
      MvPolynomial.IsWeightedHomogeneous coxWeight d (2, 5) ∧
      Irreducible d ∧ smoothInCharts d ∧
      MvPolynomial.IsHomogeneous q 2 ∧ b ≠ 0 ∧
      MvPolynomial.IsHomogeneous ℓ 1 ∧ ℓ ≠ 0 ∧ c ≠ 0 ∧
      restrictToSection d q b = MvPolynomial.C c * ℓ ^ 5 := by
  sorry

end OMA.S_mo_322498
