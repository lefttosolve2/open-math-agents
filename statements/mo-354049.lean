import Mathlib

/-!
# Unique smooth horn fillers in the Čech nerve of an open cover

https://mathoverflow.net/questions/354049
A simplex with specified vertex labels is a point of their common overlap.
In degree at least two, any two retained faces of a horn share a vertex.
Consequently compatible faces have a common base point and consistent labels.
The restriction to the horn is a diffeomorphism on each such component.
In degree two this identifies each triple-overlap triangle with the unique
comparison between the composite of its consecutive edges and its long edge.
-/

namespace OMA.S_mo_354049

open Set TopologicalSpace
open scoped Manifold ContDiff

variable {M ι : Type*} [TopologicalSpace M]

def simplexOverlap {d : ℕ} (U : ι → Opens M) (labels : Fin d → ι) : Opens M :=
  ⟨⋂ i, (U (labels i) : Set M), isOpen_iInter_of_finite fun i => (U (labels i)).isOpen⟩

def hornOverlap {d : ℕ} (U : ι → Opens M) (labels : Fin d → ι) (missing : Fin d) : Opens M :=
  ⟨⋂ j : {j : Fin d // j ≠ missing}, ⋂ i : {i : Fin d // i ≠ j.val},
    (U (labels i.val) : Set M),
    isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun i => (U (labels i.val)).isOpen⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)

theorem main : ∀ (U : ι → Opens M) (n : ℕ) (labels : Fin (n + 3) → ι) (missing : Fin (n + 3)),
    ∃ fill : (hornOverlap U labels missing) ≃ₘ⟮I, I⟯ (simplexOverlap U labels),
      ∀ x : hornOverlap U labels missing, (fill x : M) = (x : M) := by
  sorry

end OMA.S_mo_354049
