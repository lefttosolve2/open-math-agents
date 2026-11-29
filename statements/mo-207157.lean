import Mathlib

open scoped BigOperators

namespace OMA.S_mo_207157

abbrev V (n : ℕ) := Fin n → ℝ

/-- A formula in the vertex coordinates, using the minimum over the standard
simplex of barycentric weights. The empty vertex list defines the empty set. -/
noncomputable def vertexFunction {m n : ℕ} (v : Fin m → V n) (x : V n) : ℝ :=
  if m = 0 then 2 else
    1 + sInf ((fun w : Fin m → ℝ => ‖x - ∑ i, w i • v i‖) '' stdSimplex ℝ (Fin m))

/-- A formula in the half-space normals and offsets, using a finite maximum.
The empty list of inequalities defines the whole space. -/
noncomputable def halfspaceFunction {m n : ℕ} (a : Fin m → V n) (b : Fin m → ℝ)
    (x : V n) : ℝ :=
  if hm : (Finset.univ : Finset (Fin m)).Nonempty then
    1 + Finset.univ.sup' hm (fun i => (∑ j, a i j * x j) - b i)
  else 1

/-- The vertex and half-space formulas both have the given polytope as their
sublevel set at level one. -/
theorem main :
    (∀ (m n : ℕ) (v : Fin m → V n),
      {x | vertexFunction v x ≤ 1} = convexHull ℝ (Set.range v)) ∧
    (∀ (m n : ℕ) (a : Fin m → V n) (b : Fin m → ℝ),
      {x | halfspaceFunction a b x ≤ 1} =
        {x | ∀ i, (∑ j, a i j * x j) ≤ b i}) := by
  sorry

end OMA.S_mo_207157
