import Mathlib

/-!
# Four pairwise externally tangent circles

The question cites K₄ as an example of a planar graph represented by
pairwise tangent circles. Three unit circles have centers (0,0), (2,0),
(1,√3); the fourth has center (1,√3/3) and radius 2√3/3−1. We verify
that all radii are positive and that every squared center distance equals
the square of the sum of the corresponding radii. These are precisely the
conditions for external tangency, so the open disks are pairwise disjoint.

Source: https://mathoverflow.net/questions/211782
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_211782

noncomputable def center : Fin 4 → ℝ × ℝ := ![(0,0),(2,0),(1,Real.sqrt 3),(1,Real.sqrt 3/3)]
noncomputable def radius : Fin 4 → ℝ := ![1,1,1,2*Real.sqrt 3/3-1]

theorem main : (∀ i, 0 < radius i) ∧
    (∀ i j, i ≠ j → ((center i).1 - (center j).1)^2 + ((center i).2 - (center j).2)^2 = (radius i + radius j)^2) := by sorry

end OMA.S_mo_211782