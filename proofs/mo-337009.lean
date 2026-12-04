import OMAStatements.S_mo_337009
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_337009.main := by
  intro G H _ _ f g hg hk x y
  obtain ⟨a, rfl⟩ := hk (show x ∈ g.ker from hg x)
  obtain ⟨b, rfl⟩ := hk (show y ∈ g.ker from hg y)
  rw [← map_mul, ← map_mul, mul_comm]
