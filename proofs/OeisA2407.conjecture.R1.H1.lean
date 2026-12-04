import OMAReductions.R_OeisA2407_conjecture_R1
-- One cuban prime above 1000000 serves every M <= 1000000:
-- 1021417 = 584^3 - 583^3 is prime.

theorem OMA.solution : OMA.R_OeisA2407_conjecture_R1.H1 := by
  intro M hM
  refine ⟨1021417, by omega, by norm_num, ?_, 583, by norm_num, by norm_num⟩
  norm_num
