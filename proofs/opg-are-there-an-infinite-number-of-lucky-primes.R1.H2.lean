import OMAReductions.R_opg_are_there_an_infinite_number_of_lucky_primes_R1
import Mathlib

/-! The set of lucky twin pairs is contained in the set of lucky primes. -/

theorem OMA.solution : OMA.R_opg_are_there_an_infinite_number_of_lucky_primes_R1.H2 :=
  fun h => h.mono fun _ hp => ⟨hp.1, hp.2.1⟩
