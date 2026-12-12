import Mathlib

/-!
# Finiteness of nonreal modes of the linearized NLS operator

Lozio
Source https://mathoverflow.net/questions/386630 by Tao.
See W. Schlag, Stable manifolds for an orbitally unstable NLS,
https://arxiv.org/abs/math/0405435, Proposition 16 as cited by the asker.

We explain the compactness argument, also bounding the dimensions of
the spans in each open half-plane by ranks of approximations.

Use the weak energy formulation. Take E = H¹(ℝ³;ℂ) with the inner
product of −Δ+1. Let D and M be the Riesz operators for the L² form
and the form with weight φ², respectively. Both are symmetric and D
is injective. M is compact by local Rellich followed by truncation:
the tail form norm is bounded by the supremum of φ² outside the ball,
which tends to zero. This standard compact embedding is an input.

After multiplying the second row in the question by −1, the weak
eigenvalue equations for (u,v) become
    u − 2 M u − M v = λ D u,
    v − M u − 2 M v = −λ D v.
In particular they hold for every strong H² eigenvector. The result below
is for all weak eigenvectors. It uses no information on the ground state
beyond the stated properties of the forms.
-/

namespace OMA.S_mo_386630

open scoped ComplexInnerProductSpace
open Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Pair (E : Type) := WithLp 2 (E × E)

def Herm (A : E →L[ℂ] E) : Prop := ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫

noncomputable def potential (M : E →L[ℂ] E) : Pair E →L[ℂ] Pair E :=
  let U := M.comp (WithLp.fstL 2 ℂ E E)
  let V := M.comp (WithLp.sndL 2 ℂ E E)
  (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap.comp
    ((U + U + V).prod (U + (V + V)))

noncomputable def mass (D : E →L[ℂ] E) : Pair E →L[ℂ] Pair E :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap.comp
    ((D.comp (WithLp.fstL 2 ℂ E E)).prod (-(D.comp (WithLp.sndL 2 ℂ E E))))

def Mode (D M : E →L[ℂ] E) (z : ℂ) (x : Pair E) : Prop :=
  x ≠ 0 ∧ x - potential M x = z • mass D x

def modes (D M : E →L[ℂ] E) (A : Set ℂ) :=
  Submodule.span ℂ {x | ∃ z ∈ A, Mode D M z x}

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D M : E →L[ℂ] E), Herm D → Herm M → Function.Injective D → IsCompactOperator M →
    {z : ℂ | z.im ≠ 0 ∧ ∃ x, Mode D M z x}.Finite ∧
    {σ : ℝ | ∃ x, Mode D M (Complex.I * σ) x}.Finite ∧
    ∀ A : Set ℂ, (∀ z ∈ A, 0 < z.im) ∨ (∀ z ∈ A, z.im < 0) →
      FiniteDimensional ℂ ↥(modes D M A) ∧
      ∀ F : Pair E →L[ℂ] Pair E, FiniteDimensional ℂ ↥(LinearMap.range F.toLinearMap) →
        ‖potential M - F‖ < 1 →
        finrank ℂ ↥(modes D M A) ≤ finrank ℂ ↥(LinearMap.range F.toLinearMap) := by
  sorry

end OMA.S_mo_386630
