import OMAStatements.S_mo_184984
import Mathlib

/-!
# Proof of MO 184984: Graph Laplacian is positive semidefinite

Direct application of Mathlib's `SimpleGraph.posSemidef_lapMatrix`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_184984.main :=
  fun _ _ _ G _ => G.posSemidef_lapMatrix ℝ
