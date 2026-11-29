import OMAStatements.S_mo_64517
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_64517.main := by
  intro h
  letI : TopologicalSpace (Fin 3) := ⊥
  haveI : DiscreteTopology (Fin 3) := ⟨rfl⟩
  haveI : ContinuousConstSMul (Equiv.Perm (Fin 3)) (Fin 3) := ⟨fun g => continuous_of_discreteTopology⟩
  have := h (Equiv.Perm (Fin 3)) (Fin 3) 0 (Equiv.swap 1 2) (by decide)
    (by rw [nhds_discrete]; exact Filter.eventually_pure.mpr (by decide))
  exact absurd this (by decide)
