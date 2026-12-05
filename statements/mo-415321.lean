import Mathlib

open Set Topology

namespace OMA.S_mo_415321

abbrev Rotation := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- A discrete subgroup of the real rotation group admits explicit restricted
rotation coordinates on its right-coset space. Here (V) isolates the identity
in the subgroup, and (e) is an existing rotation parametrization on (U).
The quotient parametrization uses the same formula followed by projection,
on a ball around any chosen input point. The pairwise condition gives a
criterion for a ball to work using only the rotation parametrization. -/
theorem main :
    ∀ (Γ : Subgroup Rotation) (V : Set Rotation) (hV : IsOpen V)
    (h1 : (1 : Rotation) ∈ V) (hΓ : ∀ g ∈ V, g ∈ Γ → g = 1)
    (U : Set (EuclideanSpace ℝ (Fin 3))) (e : U → Rotation)
    (he : IsOpenEmbedding e) (x : U),
    ∃ r : ℝ, 0 < r ∧
      (∀ y z : Metric.ball x r, (e y.val)⁻¹ * e z.val ∈ V) ∧
      IsOpenEmbedding (fun y : Metric.ball x r => (e y.val : Rotation ⧸ Γ)) := by
  sorry

end OMA.S_mo_415321
