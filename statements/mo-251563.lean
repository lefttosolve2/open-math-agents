import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Smooth quotients and separation of orbits

Source: https://mathoverflow.net/questions/251563

Consider a unipotent algebraic group `G` over `C` acting polynomially on `C^n`. Suppose that
the quotient exists as an analytical geometric quotient, i.e., `C^n / G` is a smooth complex
analytic manifold and the quotient map `C^n -> C^n / G` is complex analytic (with holomorphic
functions on open subsets of `C^n / G` coinciding with `G`-invariant holomorphic functions
upstairs). Do `G`-invariants (polynomial or global complex-analytic) separate the `G`-orbits?
-/

open scoped ContDiff

namespace OMA.S_mo_251563

/-- A subgroup `G` of `GL_m(C)` is a unipotent linear algebraic group over `C` if its
underlying set of matrices is Zariski-closed (the common zero locus of a set of complex
polynomials in the matrix entries) and every element `g` of `G` is unipotent (`g - 1` is
nilpotent). Since every unipotent matrix has determinant `1`, Zariski-closedness in `GL_m(C)`
and in `M_m(C)` coincide, and by Engel-Kolchin every unipotent linear algebraic group over `C`
is isomorphic to such a closed unipotent matrix subgroup. -/
def IsUnipotentAlgebraicGroup {m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)) : Prop :=
  (∃ S : Set (MvPolynomial (Fin m × Fin m) ℂ),
    ∀ M : Matrix (Fin m) (Fin m) ℂ,
      (∃ g : G, g.1.val = M) ↔
        ∀ P ∈ S, MvPolynomial.eval (fun ij : Fin m × Fin m => M ij.1 ij.2) P = 0) ∧
  ∀ g : G, IsNilpotent (g.1.val - 1)

/-- A left action of `G <= GL_m(C)` on `C^n` is polynomial if every coordinate of `g . x` is
given by a complex polynomial in the matrix entries of `g` and the coordinates of `x`. -/
def IsPolynomialAction {m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)) (n : ℕ)
    [MulAction G (Fin n → ℂ)] : Prop :=
  ∀ i : Fin n, ∃ P : MvPolynomial ((Fin m × Fin m) ⊕ Fin n) ℂ,
    ∀ (g : G) (x : Fin n → ℂ),
      (g • x) i =
        MvPolynomial.eval (Sum.elim (fun jk : Fin m × Fin m => g.1.val jk.1 jk.2) x) P

/-- The orbit space `C^n / G` (endowed with the quotient topology) together with a
`d`-dimensional complex chart structure is an analytical geometric quotient if `C^n / G` is a
Hausdorff, second-countable smooth complex-analytic manifold of dimension `d`, the canonical
quotient map `pi : C^n -> C^n / G` is open and complex-analytic, and a complex-valued function
on any open subset `U` of `C^n / G` is complex-analytic if and only if its pullback along `pi`
is complex-analytic on `pi^{-1}(U)`. -/
def IsAnalyticalGeometricQuotient {m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)) (n d : ℕ)
    [MulAction G (Fin n → ℂ)]
    [ChartedSpace (Fin d → ℂ) (MulAction.orbitRel.Quotient G (Fin n → ℂ))] : Prop :=
  let Q := MulAction.orbitRel.Quotient G (Fin n → ℂ)
  let π : (Fin n → ℂ) → Q := Quotient.mk (MulAction.orbitRel G (Fin n → ℂ))
  let Id := modelWithCornersSelf ℂ (Fin d → ℂ)
  let In := modelWithCornersSelf ℂ (Fin n → ℂ)
  let I1 := modelWithCornersSelf ℂ ℂ
  T2Space Q ∧
  SecondCountableTopology Q ∧
  IsManifold Id ω Q ∧
  IsOpenMap π ∧
  ContMDiff In Id ω π ∧
  ∀ (U : Set Q), IsOpen U → ∀ (f : Q → ℂ),
    ContMDiffOn Id I1 ω f U ↔ ContMDiffOn In I1 ω (f ∘ π) (π ⁻¹' U)

/-- Polynomial `G`-invariants in `C[x_1, ..., x_n]^G` separate the `G`-orbits in `C^n`. -/
def PolynomialInvariantsSeparateOrbits {m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)) (n : ℕ)
    [MulAction G (Fin n → ℂ)] : Prop :=
  ∀ x y : Fin n → ℂ, MulAction.orbit G x ≠ MulAction.orbit G y →
    ∃ P : MvPolynomial (Fin n) ℂ,
      (∀ (g : G) (z : Fin n → ℂ), MvPolynomial.eval (g • z) P = MvPolynomial.eval z P) ∧
      MvPolynomial.eval x P ≠ MvPolynomial.eval y P

/-- Global complex-analytic (entire holomorphic) `G`-invariants in `O(C^n)^G` separate the
`G`-orbits in `C^n`. -/
def AnalyticInvariantsSeparateOrbits {m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)) (n : ℕ)
    [MulAction G (Fin n → ℂ)] : Prop :=
  ∀ x y : Fin n → ℂ, MulAction.orbit G x ≠ MulAction.orbit G y →
    ∃ f : (Fin n → ℂ) → ℂ,
      ContDiff ℂ ω f ∧
      (∀ (g : G) (z : Fin n → ℂ), f (g • z) = f z) ∧
      f x ≠ f y

/-- Do `G`-invariants (polynomial or global complex-analytic) necessarily separate the orbits
whenever a unipotent algebraic group `G` over `C` acts polynomially on `C^n` and the quotient
`C^n / G` exists as a smooth complex-analytic geometric quotient? -/
theorem main :
    ∀ (m n d : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ))
      [MulAction G (Fin n → ℂ)]
      [ChartedSpace (Fin d → ℂ) (MulAction.orbitRel.Quotient G (Fin n → ℂ))],
      IsUnipotentAlgebraicGroup G →
      IsPolynomialAction G n →
      IsAnalyticalGeometricQuotient G n d →
      PolynomialInvariantsSeparateOrbits G n ∨ AnalyticInvariantsSeparateOrbits G n := by
  sorry

end OMA.S_mo_251563
