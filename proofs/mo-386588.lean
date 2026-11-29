import OMAStatements.S_mo_386588
import Mathlib

open OMA.S_mo_386588

theorem OMA.solution : type_of% @OMA.S_mo_386588.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have hA : ∀ S ∈ ({1, 3, 4, 5, 9} : Finset ℕ).powerset, ∑ i ∈ S, i ≠ 11 := by decide +kernel
  have hB : ∀ S ∈ ({2, 6, 7, 8, 10} : Finset ℕ).powerset, ∑ i ∈ S, i ≠ 11 := by decide +kernel
  intro S h
  rcases h with h | h
  · exact hA S (Finset.mem_powerset.2 h)
  · exact hB S (Finset.mem_powerset.2 h)
