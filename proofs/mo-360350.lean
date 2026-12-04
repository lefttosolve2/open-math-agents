import OMAStatements.S_mo_360350
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_360350.main := by
  intro A _ k
  refine ⟨LinearMap.single A (fun _ => A) 0, LinearMap.proj 0, ?_⟩
  ext
  simp
