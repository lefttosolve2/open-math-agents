import OMAStatements.S_arxiv_2312_17577

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_17577.main := by
  intro n m r N Ω A Ab B Bb M hM C hC x w z v
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  apply forall_congr'
  intro ω
  dsimp only
  let X := x k ω
  let Z := z k ω
  let V := v k ω
  let U := M (Z - Ab X,V)
  have hU : U = M (Z,0) + M (0,V) - M (Ab X,0) := by
    dsimp [U]
    rw [← map_add,← map_sub]
    congr 1
    ext <;> simp
  have hB : A X + B U = C.symm X + B (M (Z,0)) + B (M (0,V)) := by
    rw [hU,map_sub,map_add,hC]
    abel
  have hz : Ab X + Bb U = Z := by
    dsimp [U]
    rw [hM]
    abel
  change x (k+1) ω = A X + B U + w k ω • (Ab X + Bb U) ↔ _
  rw [hB,hz]
  constructor
  · intro h
    have hh := congrArg C h
    simp only [map_add,map_smul,LinearEquiv.apply_symm_apply] at hh
    rw [hh]
    abel
  · intro h
    change X = C (x (k+1) ω) - C (B (M (Z,0))) -
      C (B (M (0,V))) - w k ω • C Z at h
    apply C.injective
    simp only [map_add,map_smul,LinearEquiv.apply_symm_apply]
    rw [h]
    abel
