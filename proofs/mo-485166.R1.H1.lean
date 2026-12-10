import OMAReductions.R_mo_485166_R1
import Mathlib

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_mo_485166_R1.H1 := by
  refine ⟨125000, by norm_num, by decide, ⟨50, by norm_num⟩, ⟨13, 124987, by norm_num, by norm_num, by norm_num⟩⟩
