import OMAStatements.S_mo_301974
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_301974.main := by
  refine ⟨fun x => Real.exp_pos _, fun x => by rw [Real.sin_add_two_pi], ?_, fun x => hasDerivAt_const x 1⟩
  exact ((Real.hasDerivAt_sin 0).neg.exp).congr_deriv (by simp)
