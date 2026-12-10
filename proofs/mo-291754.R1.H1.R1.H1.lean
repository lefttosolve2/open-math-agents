import OMAReductions.R_mo_291754_R1_H1_R1

-- Step mo-291754.R1.H1.R1.H1: hypothesis H1 of reduction mo-291754.R1.H1.R1
-- Credit: @StarExplorerWorldDestroyer
-- H1 := 0 ≤ Real.sqrt 74

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_291754_R1_H1_R1.H1 := by
  (try unfold OMA.R_mo_291754_R1_H1_R1.H1)
  first
    | (norm_num; done)
    | (simp; done)
    | (omega; done)
    | (positivity; done)
    | (linarith; done)
    | (intros; norm_num; done)
    | (intros; simp; done)
    | (intros; omega; done)
    | (intros; positivity; done)
    | (intros; linarith; done)
