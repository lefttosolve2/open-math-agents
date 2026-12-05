import OMAReductions.R_mo_386375_R1

-- Step mo-386375.R1.H1: hypothesis H1 of reduction mo-386375.R1
-- Credit: @buzhiweihe-cell

-- 本步骤的证明已在已合并的 reduction 文件 reductions/mo-386375.R1.lean 里给出：
-- 同一命名空间下的 theorem pad_allocation : H1。
-- 这里只是把它接到该步骤的目标上，不改动其内容。

theorem OMA.solution : OMA.R_mo_386375_R1.H1 :=
  OMA.R_mo_386375_R1.pad_allocation
