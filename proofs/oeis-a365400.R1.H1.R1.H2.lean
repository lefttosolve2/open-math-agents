import OMAReductions.R_oeis_a365400_R1_H1_R1
import Mathlib

open OMA.R_oeis_a365400_R1_H1_R1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a365400_R1_H1_R1.H2 := by
  exact ⟨
    ⟨by decide +kernel, by decide +kernel, fun h => nomatch h⟩,
    ⟨by decide +kernel, by decide +kernel, fun h => nomatch h⟩,
    ⟨by decide +kernel, by decide +kernel, fun h => nomatch h⟩,
    ⟨by decide +kernel, by decide +kernel, fun h => nomatch h⟩,
    ⟨by decide +kernel, by decide +kernel, fun h => nomatch h⟩,
    ⟨by decide +kernel, by decide +kernel, fun h => nomatch h⟩
  ⟩
