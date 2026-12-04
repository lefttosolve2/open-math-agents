import OMAReductions.R_oeis_a096469_R1
import Mathlib

/-! Proof of step `oeis-a096469.R1.H1`. -/

-- Step oeis-a096469.R1.H1: explicit concatenated-power prime witnesses
-- Credit: @wqty123

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a096469_R1.H1 := by
  intro n hn hnle
  interval_cases n
  · refine ⟨1, by decide +kernel, ?_⟩
    rw [show OMA.S_oeis_a096469.concatPowers 1 1 = 11 by decide +kernel]
    norm_num
  · refine ⟨3, by decide +kernel, ?_⟩
    rw [show OMA.S_oeis_a096469.concatPowers 3 2 = 139 by decide +kernel]
    norm_num
  · refine ⟨33, by decide +kernel, ?_⟩
    rw [show OMA.S_oeis_a096469.concatPowers 33 3 = 133108935937 by decide +kernel]
    norm_num
