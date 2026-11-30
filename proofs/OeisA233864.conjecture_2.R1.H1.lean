import OMAReductions.R_OeisA233864_conjecture_2_R1
import Mathlib

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_OeisA233864_conjecture_2_R1.H1 := by
  intro n hn hle
  interval_cases n <;> (first
    | exact ⟨1, by decide +kernel, by decide +kernel, by decide +kernel⟩
    | exact ⟨2, by decide +kernel, by decide +kernel, by decide +kernel⟩
    | exact ⟨4, by decide +kernel, by decide +kernel, by decide +kernel⟩
    | exact ⟨8, by decide +kernel, by decide +kernel, by decide +kernel⟩
    | exact ⟨9, by decide +kernel, by decide +kernel, by decide +kernel⟩
    | exact ⟨18, by decide +kernel, by decide +kernel, by decide +kernel⟩
    | exact ⟨16, by decide +kernel, by decide +kernel, by decide +kernel⟩
    | exact ⟨32, by decide +kernel, by decide +kernel, by decide +kernel⟩
    | exact ⟨36, by decide +kernel, by decide +kernel, by decide +kernel⟩
    | exact ⟨49, by decide +kernel, by decide +kernel, by decide +kernel⟩
    | exact ⟨64, by decide +kernel, by decide +kernel, by decide +kernel⟩
    | exact ⟨72, by decide +kernel, by decide +kernel, by decide +kernel⟩)
