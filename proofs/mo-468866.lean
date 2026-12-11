import OMAStatements.S_mo_468866
import Mathlib

/-!
Disproof. The statement quantifies over every smooth manifold `X`, including the empty one.
For `X = PEmpty` (an empty manifold, with the zero homology class), the conclusion asks for a
connected, hence nonempty, space `Y` together with a map `Y → PEmpty`, which cannot exist.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468866.main) := by
  intro h
  let _ : ChartedSpace (OMA.S_mo_468866.EuclideanModel 0) PEmpty := ChartedSpace.empty _ _
  obtain ⟨Y, _, _, _, _, _, _, hconn, f, -⟩ := h 3 (by norm_num) 0 0 PEmpty 0
  exact (f (Classical.arbitrary Y)).elim
