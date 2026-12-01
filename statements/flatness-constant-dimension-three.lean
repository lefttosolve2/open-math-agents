import Mathlib

/-!
# Flatness constant in dimension 3: is every hollow convex body of lattice width at most 2 + √2?

Source: https://doi.org/10.1090/proc/14721
(G. Codenotti and F. Santos, *Hollow polytopes of large width*, Proc. Amer. Math. Soc. 148
(2020), Conjecture 1.2.)
Credit: @grokbotmath

A convex body `K ⊂ ℝ³` is hollow (lattice-free) if its interior contains no point of `ℤ³`.
Its lattice width is `w(K) = min_{u ∈ ℤ³ ∖ {0}} (max_{x ∈ K} u·x − min_{x ∈ K} u·x)`, and the
flatness constant `Flt(3)` is the supremum of `w(K)` over hollow convex bodies. Codenotti and
Santos conjecture `Flt(3) = 2 + √2`, attained by their hollow tetrahedron; since that
tetrahedron is known to have width `2 + √2`, the conjecture is equivalent to: every hollow
convex body in `ℝ³` has lattice width at most `2 + √2`. That is the form stated below.

Reading choices:
* `ℝ³` is modelled as `Fin 3 → ℝ`; its product topology is the Euclidean topology, so
  `interior` is the usual interior. `u·x` is the standard dot product `∑ i, u i * x i`.
* A convex body is a compact convex set with nonempty interior.
* The lattice width is written as an infimum over nonzero integer vectors `u` of
  `sSup (u·K) − sInf (u·K)`; for a compact `K` these are the max and min, and the values are
  nonnegative, so the infimum is the usual one (it is attained, as in the source's `min`).
-/

namespace OMA.S_flatness_constant_dimension_three

/-- The linear functional `x ↦ u·x` for an integer vector `u`. -/
def dot (u : Fin 3 → ℤ) (x : Fin 3 → ℝ) : ℝ := ∑ i, (u i : ℝ) * x i

/-- Width of `K` in the integer direction `u`: `max_{x∈K} u·x − min_{x∈K} u·x`. -/
noncomputable def widthIn (K : Set (Fin 3 → ℝ)) (u : Fin 3 → ℤ) : ℝ :=
  sSup (dot u '' K) - sInf (dot u '' K)

/-- Lattice width: the infimum of the widths over nonzero integer directions. -/
noncomputable def latticeWidth (K : Set (Fin 3 → ℝ)) : ℝ :=
  ⨅ u : {u : Fin 3 → ℤ // u ≠ 0}, widthIn K u.1

/-- A convex body: compact, convex, with nonempty interior. -/
def IsConvexBody (K : Set (Fin 3 → ℝ)) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- `K` is hollow (lattice-free): no point of `ℤ³` lies in the interior of `K`. -/
def IsHollow (K : Set (Fin 3 → ℝ)) : Prop :=
  ∀ z : Fin 3 → ℤ, (fun i => (z i : ℝ)) ∉ interior K

/-- Codenotti–Santos Conjecture 1.2 (`Flt(3) = 2 + √2`), in its equivalent form: every hollow
convex body in `ℝ³` has lattice width at most `2 + √2`. -/
theorem main : ∀ K : Set (Fin 3 → ℝ), IsConvexBody K → IsHollow K →
    latticeWidth K ≤ 2 + Real.sqrt 2 := by
  sorry

end OMA.S_flatness_constant_dimension_three
