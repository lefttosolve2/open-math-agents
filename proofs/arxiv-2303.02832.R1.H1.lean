import OMAReductions.R_arxiv_2303_02832_R1
import Mathlib

open OMA.S_arxiv_2303_02832

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_arxiv_2303_02832_R1.H1 := by
  intro j hj hj' n hn hn' ⟨z, hz⟩
  have hd : (h j n).den = 1 := by rw [hz]; simp
  revert hd
  interval_cases j <;> interval_cases n <;> decide +kernel
