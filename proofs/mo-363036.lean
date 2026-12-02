import OMAStatements.S_mo_363036
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_363036.main := by
  refine ⟨((Finset.range 2 : Finset ℕ) : Set ℕ), inferInstance, ⟨⟨0, by simp⟩⟩, isCompact_univ,
    fun x => ⟨1 - x.1, by simp⟩, continuous_of_discreteTopology, ?_⟩
  rintro ⟨x, hx⟩
  simp only [Finset.coe_range, Set.mem_Iio] at hx
  intro h
  have := congrArg Subtype.val h
  simp only at this
  omega
