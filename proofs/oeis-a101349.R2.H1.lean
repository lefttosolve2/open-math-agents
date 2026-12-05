import OMAReductions.R_oeis_a101349_R2

-- Step oeis-a101349.R2.H1: hypothesis H1 of reduction oeis-a101349.R2
-- Credit: @buzhiweihe-cell

-- 本步骤的证明已在已合并的 reduction 文件 reductions/oeis-a101349.R2.lean 里给出：
-- 同一命名空间下的 theorem h1_proof : H1（reduction 作者 @hafidh561）。
-- 这里只是把它接到该步骤的目标上，不改动其内容。

theorem OMA.solution : OMA.R_oeis_a101349_R2.H1 :=
  OMA.R_oeis_a101349_R2.h1_proof
