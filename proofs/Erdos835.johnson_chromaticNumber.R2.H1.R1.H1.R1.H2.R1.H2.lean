import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1

-- Step Erdos835.johnson_chromaticNumber.R2.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos835.johnson_chromaticNumber.R2.H1.R1.H1.R1.H2.R1
-- Credit: @buzhiweihe-cell

-- 本步骤的证明已在已合并的 reduction 文件 reductions/Erdos835.johnson_chromaticNumber.R2.H1.R1.H1.R1.H2.R1.lean 里给出：
-- 同一命名空间下的 theorem bridge_from_parent : H2（reduction 作者 @PetrouilFan）。
-- 这里只是把它接到该步骤的目标上，不改动其内容。

theorem OMA.solution : OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1.H2 :=
  OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1.bridge_from_parent
