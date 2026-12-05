import OMAReductions.R_Irrational_irrational_e_times_pi_R1

-- Step Irrational.irrational_e_times_pi.R1.H2: hypothesis H2 of reduction Irrational.irrational_e_times_pi.R1
-- Credit: @buzhiweihe-cell

-- 本步骤的证明已在已合并的 reduction 文件 reductions/Irrational.irrational_e_times_pi.R1.lean 里给出：
-- 同一命名空间下的 lemma transfer_is_proved : H2（reduction 作者 @PetrouilFan）。
-- 这里只是把它接到该步骤的目标上，不改动其内容。

theorem OMA.solution : OMA.R_Irrational_irrational_e_times_pi_R1.H2 :=
  OMA.R_Irrational_irrational_e_times_pi_R1.transfer_is_proved
