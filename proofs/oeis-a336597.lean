import OMAStatements.S_oeis_a336597
import Mathlib

open OMA.S_oeis_a336597

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a336597.main) := by
  intro h
  have h9 : Qualifies 441 9 := by
    unfold Qualifies positiveCount negativeCount
    decide +kernel
  have h49 : Qualifies 441 49 := by
    unfold Qualifies positiveCount negativeCount
    decide +kernel
  rcases h 441 (by omega) with ⟨k, hk, hu⟩ | hn
  · have e9 := hu 9 h9
    have e49 := hu 49 h49
    omega
  · exact hn ⟨9, h9⟩
