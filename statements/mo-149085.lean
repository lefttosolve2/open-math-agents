import Mathlib

/-!
# Counting Special Rational Points on Cubic Surfaces

Source: https://mathoverflow.net/questions/149085
Credit: @para1lel

This states Y. Zhao's conjectured positive linear asymptotic for the special
points on the two diagonal cubic surfaces. The reported numerical ratio is
approximate, and the leading constant may depend on the surface.

The author's comments specify plane sections over ℚ. For k = 2 and k = 3
the surfaces have no ℚ-lines or ℚ-conics, so the rational sections are
geometrically irreducible singular plane cubics. Such a cubic has a unique
geometric singular point, defined over ℚ, and projection from it gives the
rational parametrization. Integer representatives are counted as in the source.
-/

namespace OMA.S_mo_149085

open Filter
open scoped BigOperators Topology

/-- The defining cubic in homogeneous coordinates. -/
def cubic {R : Type*} [CommRing R] (k : ℤ) (P : Fin 4 → R) : R :=
  P 0 ^ 3 + P 1 ^ 3 + P 2 ^ 3 - (k : R) * P 3 ^ 3

/-- A plane parametrized by three spanning vectors in ℚ⁴. -/
def planeMap {R : Type*} [CommRing R] [Algebra ℚ R]
    (basis : Fin 3 → Fin 4 → ℚ) (v : Fin 3 → R) : Fin 4 → R :=
  fun i => ∑ j, algebraMap ℚ R (basis j i) * v j

noncomputable def planeSection (k : ℤ) (basis : Fin 3 → Fin 4 → ℚ) :
    MvPolynomial (Fin 3) ℚ :=
  cubic k (planeMap basis MvPolynomial.X)

/-- At a point of the section, singularity is vanishing of its three first partials. -/
def SingularAt (f : MvPolynomial (Fin 3) ℚ) (v : Fin 3 → ℚ) : Prop :=
  ∀ j, MvPolynomial.eval v (MvPolynomial.pderiv j f) = 0

def RationalSection (k : ℤ) (basis : Fin 3 → Fin 4 → ℚ) : Prop :=
  let f := planeSection k basis
  LinearIndependent ℚ basis ∧
    Irreducible (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) f) ∧
    ∃ v : Fin 3 → ℚ, v ≠ 0 ∧ MvPolynomial.eval v f = 0 ∧ SingularAt f v

def OnRationalSection (k : ℤ) (P : Fin 4 → ℤ)
    (basis : Fin 3 → Fin 4 → ℚ) (v : Fin 3 → ℚ) : Prop :=
  RationalSection k basis ∧ planeMap basis v = fun i => (P i : ℚ)

/-- A primitive integer point that lies on a rational section and is singular
on every rational section through it. -/
def SpecialPoint (k : ℤ) (P : Fin 4 → ℤ) : Prop :=
  cubic k P = 0 ∧
    Nat.gcd (Nat.gcd (P 0).natAbs (P 1).natAbs) (Nat.gcd (P 2).natAbs (P 3).natAbs) = 1 ∧
    (∃ basis v, OnRationalSection k P basis v) ∧
    ∀ basis v, OnRationalSection k P basis v → SingularAt (planeSection k basis) v

def height (P : Fin 4 → ℤ) : ℕ :=
  Finset.univ.sup fun i => (P i).natAbs

noncomputable def specialCount (k : ℤ) (N : ℕ) : ℕ :=
  {P : Fin 4 → ℤ | SpecialPoint k P ∧ height P < N}.ncard

theorem main :
    ∀ k : ℤ, k = 2 ∨ k = 3 → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun N : ℕ => (specialCount k N : ℝ) / N) atTop (𝓝 c) := by
  sorry

end OMA.S_mo_149085

