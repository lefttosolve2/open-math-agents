import OMAStatements.S_oeis_a239068
import Mathlib

open OMA.S_oeis_a239068

theorem OMA.solution : type_of% @OMA.S_oeis_a239068.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rcases hk with ⟨hklo, hkhi⟩
    interval_cases k <;> norm_num [powsum]
  · norm_num
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rcases hk with ⟨hklo, hkhi⟩
    interval_cases k <;> norm_num [powsum]
  · norm_num
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rcases hk with ⟨hklo, hkhi⟩
    interval_cases k <;> norm_num [powsum]
  · norm_num
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rcases hk with ⟨hklo, hkhi⟩
    interval_cases k <;> norm_num [powsum]
  · norm_num
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rcases hk with ⟨hklo, hkhi⟩
    interval_cases k <;> norm_num [powsum]
  · norm_num
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rcases hk with ⟨hklo, hkhi⟩
    interval_cases k <;> norm_num [powsum]
  · norm_num
