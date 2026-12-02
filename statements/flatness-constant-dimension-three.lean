import Mathlib

/-!
# The flatness constant in dimension three

Source: https://www.openproblemgarden.org/op/flatness_constant_in_dimension_3 · problem of
K. Bezdek and others on lattice-free convex bodies.

The flatness constant `Flt(3)` is the supremum of the lattice widths of hollow (lattice-free)
convex bodies in `ℝ³`. It is conjectured that every hollow convex body has lattice width at most
`2 + √2`.

Credit: @jazspid
-/

namespace OMA.S_flatness_constant_dimension_three

/-- The width of `K` in the direction of the integer vector `u`. -/
noncomputable def widthIn (K : Set (Fin 3 → ℝ)) (u : Fin 3 → ℤ) : ℝ :=
  sSup ((fun x : Fin 3 → ℝ => ∑ i : Fin 3, (u i : ℝ) * x i) '' K) -
    sInf ((fun x : Fin 3 → ℝ => ∑ i : Fin 3, (u i : ℝ) * x i) '' K)

/-- The lattice width of `K`: the minimum of `widthIn` over nonzero integer directions. -/
noncomputable def latticeWidth (K : Set (Fin 3 → ℝ)) : ℝ :=
  sInf {w : ℝ | ∃ u : Fin 3 → ℤ, u ≠ 0 ∧ w = widthIn K u}

/-- `K` is hollow: no lattice point lies in its interior. -/
def IsHollow (K : Set (Fin 3 → ℝ)) : Prop :=
  ∀ p : Fin 3 → ℤ, (fun i => (p i : ℝ)) ∉ interior K

/-- Is every hollow convex body in `ℝ³` of lattice width at most `2 + √2`? -/
theorem main :
    ∀ K : Set (Fin 3 → ℝ), Convex ℝ K → IsHollow K →
      latticeWidth K ≤ 2 + Real.sqrt 2 := by
  sorry

end OMA.S_flatness_constant_dimension_three
