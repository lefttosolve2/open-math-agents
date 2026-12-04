import OMAReductions.R_oeis_a051451_R1

-- Step oeis-a051451.R1.H1: hypothesis H1 of reduction oeis-a051451.R1
-- Credit: @buzhiweihe-cell

-- 本步骤的证明已在已合并的 reduction 文件 reductions/oeis-a051451.R1.lean 里给出：
-- 同一命名空间下的 theorem finite_part : H1（reduction 作者 @hafidh561）。
-- 这里只是把它接到该步骤的目标上，不改动其内容。

theorem OMA.solution : OMA.R_oeis_a051451_R1.H1 :=
  OMA.R_oeis_a051451_R1.finite_part
