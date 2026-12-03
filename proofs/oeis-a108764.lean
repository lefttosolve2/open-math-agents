import OMAStatements.S_oeis_a108764
import Mathlib

open OMA.S_oeis_a108764

theorem OMA.solution : type_of% @OMA.S_oeis_a108764.main :=
  ⟨{n | ∃ p ∈ supersingularPrimes, ∃ q ∈ supersingularPrimes, p * q = n}, fun _ => Iff.rfl,
    fun s hs => Set.ext fun n => hs n⟩
