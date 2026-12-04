import OMAReductions.R_oeis_a088643_R1_H1_R2

-- Step oeis-a088643.R1.H1.R2.H1: hypothesis H1 of reduction oeis-a088643.R1.H1.R2
-- Credit: @buzhiweihe-cell

-- 本步骤的证明已在已合并的 reduction 文件 reductions/oeis-a088643.R1.H1.R2.lean 里给出：
-- 同一命名空间下的 theorem contracted_row : H1。
-- 这里只是把它接到该步骤的目标上，不改动其内容。

theorem OMA.solution : OMA.R_oeis_a088643_R1_H1_R2.H1 :=
  OMA.R_oeis_a088643_R1_H1_R2.contracted_row
