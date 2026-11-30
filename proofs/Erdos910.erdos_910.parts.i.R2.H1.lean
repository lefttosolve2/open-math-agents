import OMAReductions.R_Erdos910_erdos_910_parts_i_R2
import Mathlib

/-!
The case n = 0 is vacuous: the space of functions on the empty index type has at most one point,
so it contains no nontrivial set.
-/

theorem OMA.solution : OMA.R_Erdos910_erdos_910_parts_i_R2.H1 := by
  intro X _ hXn
  obtain ⟨x, _, y, _, hxy⟩ := hXn
  exact absurd (PiLp.ext (fun i => Fin.elim0 i)) hxy
