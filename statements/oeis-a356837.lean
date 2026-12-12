import Mathlib

/-!
# A356837: Coordination sequence of the {3,5,3} hyperbolic honeycomb

Source: https://oeis.org/A356837
Credit: @jakobbb (restating an earlier file by @vivanpoddar)

`a(n)` is the number of vertices of the {3,5,3} honeycomb of hyperbolic 3-space (icosahedral
cells, three around each edge) at edge-distance exactly `n` from a fixed vertex.

The honeycomb is described by its symmetry group, the Coxeter group `[3,5,3]` with simple
reflections `s₀, s₁, s₂, s₃`: the vertices correspond to the cosets `g⟨s₁, s₂, s₃⟩` (the vertex
stabilizer is the icosahedral group `[5,3]`, of order 120), and `g⟨s₁, s₂, s₃⟩` is joined to
`g s₀ ⟨s₁, s₂, s₃⟩`. An exact computation with the reflection representation of `[3,5,3]` over
`ℚ(√5)` reproduces the DATA `1, 20, 260, 3212, 39470` for `n ≤ 4` from this description.

Conjecture (Chai Wah Wu, Nov 18 2025):
`a(n) = 13 a(n-1) - 11 a(n-2) + 29 a(n-3) - 29 a(n-4) + 11 a(n-5) - 13 a(n-6) + a(n-7)` for `n > 7`,
equivalently the rational generating function recorded in the entry.
-/

namespace OMA.S_oeis_a356837

/-- The Coxeter matrix of `[3,5,3]`. -/
def M : CoxeterMatrix (Fin 4) where
  M := !![1, 3, 2, 2;
          3, 1, 5, 2;
          2, 5, 1, 3;
          2, 2, 3, 1]
  off_diagonal := by intro i i' h; fin_cases i <;> fin_cases i' <;> simp_all

/-- The vertex stabilizer `⟨s₁, s₂, s₃⟩`. -/
def stab : Subgroup M.Group := Subgroup.closure {M.simple 1, M.simple 2, M.simple 3}

/-- The vertices of the honeycomb. -/
abbrev Vertex := M.Group ⧸ stab

/-- The edges: `g⟨s₁, s₂, s₃⟩` is joined to `g s₀ ⟨s₁, s₂, s₃⟩`. -/
def honeycomb : SimpleGraph Vertex :=
  SimpleGraph.fromRel fun x y => ∃ g : M.Group,
    x = QuotientGroup.mk g ∧ y = QuotientGroup.mk (g * M.simple 0)

/-- A356837(n): the number of vertices at distance `n` from the vertex `⟨s₁, s₂, s₃⟩`. -/
noncomputable def a (n : ℕ) : ℕ :=
  {x : Vertex | honeycomb.dist (QuotientGroup.mk 1) x = n}.ncard

theorem main : ∀ n : ℕ, 7 < n →
    (a n : ℤ) = 13 * a (n - 1) - 11 * a (n - 2) + 29 * a (n - 3) - 29 * a (n - 4) +
      11 * a (n - 5) - 13 * a (n - 6) + a (n - 7) := by
  sorry

end OMA.S_oeis_a356837
