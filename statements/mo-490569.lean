import Mathlib

/-!
# Exact finite rank formula for the maximal embedding dimension of M_g

Source: https://mathoverflow.net/questions/490569 (Jason Starr)
Credit: @asternberg

For g≥2 enumerate actions by full automorphism groups as in the PR.
The finite list uses Hurwitz's bound, signatures, generating tuples
and restriction of actions, discarding a type extending to a larger
action of the same deformation dimension. For each surviving type
use the representation on quadratic differentials. For 1≤d≤|G|,
average all degree-d monomials over G. Stack their coefficient vectors
as the columns of one matrix. Use all pairwise products of total
degree ≤|G| as columns of a second. Take the **maximum of the first
rank minus the second rank** over the finite list.

Here is the cotangent calculation behind the formula. A is the
invariant algebra, ε evaluation at the origin, g the list of averaged
monomials, low the projection to degrees ≤|G|. The positive elements
of the list generate by Noether's degree bound. The theorem directly
computes the full cotangent dimension, including all relations with
terms of degrees beyond the cutoff. The span of a list of polynomial
vectors has dimension equal to the column rank in the monomial basis.
-/

namespace OMA.S_mo_490569

open Module Submodule
noncomputable section
variable {A : Type} [CommRing A] [Algebra ℂ A]

def positive (ε : A →ₐ[ℂ] ℂ) : Submodule ℂ A := LinearMap.ker ε.toLinearMap

def decomposable (ε : A →ₐ[ℂ] ℂ) : Submodule ℂ A :=
  span ℂ {z | ∃ x y : A, ε x = 0 ∧ ε y = 0 ∧ x*y=z}

def cotangent (ε : A →ₐ[ℂ] ℂ) :=
  (positive ε) ⧸ ((decomposable ε).comap (positive ε).subtype)

theorem main : ∀ (A ι : Type) [CommRing A] [Algebra ℂ A] [Fintype ι]
    (ε : A →ₐ[ℂ] ℂ) (g : ι → A) (low : A →ₗ[ℂ] A),
    (∀ i, ε (g i) = 0) → Algebra.adjoin ℂ (Set.range g) = ⊤ →
    (∀ i, low (g i) = g i) →
    (∀ x, ε x = 0 → low x ∈ span ℂ (Set.range g)) →
    (∀ x y, ε x = 0 → ε y = 0 → low (x*y) = low (low x * low y)) →
    (∀ i j, low (g i * g j) = g i * g j ∨ low (g i * g j) = 0) →
    let W := span ℂ (Set.range g)
    let B := span ℂ (Set.range fun ij : ι × ι => low (g ij.1 * g ij.2))
    W ⊓ decomposable ε = B ∧
    finrank ℂ ((positive ε) ⧸ ((decomposable ε).comap (positive ε).subtype))
      + finrank ℂ B = finrank ℂ W := by
  sorry

end
end OMA.S_mo_490569
