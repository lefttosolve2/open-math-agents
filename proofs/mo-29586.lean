import OMAStatements.S_mo_29586
import Mathlib

-- Credit: @Oceanswave

/-!
# Kernel of the Graph Laplacian

For any finite simple graph `G`, a real vector `x` lies in the kernel of the graph Laplacian
`G.lapMatrix ℝ` if and only if `x` is constant on each connected component of `G`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_29586.main := by
  intro _ _ _ G _ _
  exact G.lapMatrix_mulVec_eq_zero_iff_forall_reachable
