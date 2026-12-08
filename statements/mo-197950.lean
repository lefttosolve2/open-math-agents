import Mathlib

/-!
# Existence of triangulation of Lipschitz domains

Source: https://mathoverflow.net/questions/197950 (shuhalo, CC BY-SA 3.0).
Credit: @jeremyfo

The source: consider a bounded Lipschitz domain `Ω ⊂ ℝⁿ`.
Q1: Can its closure `Ω̅` be triangulated?
Q2: If yes, can the triangulation be chosen as finite? Furthermore, how regular can the
triangulation be? [...]

`main` states the positive answer to Q1, the question of the title: the closure of every
bounded Lipschitz domain is homeomorphic to the underlying space of a finite simplicial complex.
A bounded Lipschitz domain whose closure admits no triangulation is a proof of the negation of
`main`.

Reading choices, where the source leaves something implicit:
* `ℝⁿ` is `EuclideanSpace ℝ (Fin (n + 1))`, so the dimension is at least `1` (in dimension `0`
  there is no proper boundary and nothing to ask).
* A domain is a nonempty connected open set (`IsConnected` includes nonemptiness).
* Lipschitz domain, in the usual sense (Grisvard, Stein): near every boundary point `x`, after a
  rigid motion `y ↦ e (y - x)` (`e` a linear isometry), `Ω` is the region strictly below the graph
  of a Lipschitz function `g : ℝⁿ⁻¹ → ℝ` of the first `n - 1` coordinates. "Near `x`" is an open
  neighbourhood `U` of `x`; requiring it to be a cylinder gives the same notion, since the
  condition passes to smaller neighbourhoods. A Lipschitz function on a piece of `ℝⁿ⁻¹` extends
  to all of `ℝⁿ⁻¹` with the same constant (McShane), so `g` is taken globally Lipschitz.
  Below/above makes no difference, as `e` may reverse the last axis.
* A triangulation is a homeomorphism from the underlying space of a simplicial complex
  (Mathlib's `Geometry.SimplicialComplex`, with its rectilinear simplices in some `ℝᵐ`) onto
  `Ω̅`. Since `Ω̅` is compact and a compact simplicial complex has finitely many simplices, every
  triangulation of `Ω̅` is finite, and the complex is required to be finite; this also makes the
  subspace topology of `K.space` agree with the usual weak topology of a complex. So Q1 and the
  first part of Q2 are the same question.

Status in the source thread (checked 2026-12-07): no answers and no comments.

Not stated here: the regularity part of Q2 (simplices meeting the boundary in at most one face,
flat interior faces).
-/

namespace OMA.S_mo_197950

open Set

/-- `Ω ⊆ ℝⁿ⁺¹` is a Lipschitz domain: a nonempty connected open set which, near each of its
boundary points, after a rigid motion is the set of points strictly below the graph of a
Lipschitz function of the first `n` coordinates. -/
def IsLipschitzDomain {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧
    ∀ x ∈ frontier Ω,
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
        (g : EuclideanSpace ℝ (Fin n) → ℝ) (L : NNReal) (U : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        LipschitzWith L g ∧ IsOpen U ∧ x ∈ U ∧
          ∀ y ∈ U, (y ∈ Ω ↔
            e (y - x) (Fin.last n) <
              g ((EuclideanSpace.equiv (Fin n) ℝ).symm
                (fun i => e (y - x) (Fin.castSucc i))))

theorem main :
    ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      Bornology.IsBounded Ω → IsLipschitzDomain Ω →
        ∃ (m : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m))),
          K.faces.Finite ∧ Nonempty (K.space ≃ₜ closure Ω) := by
  sorry

end OMA.S_mo_197950
