import OMAStatements.S_mo_363006

open OMA.S_mo_363006

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363006.main) := by
  intro h
  obtain ⟨H, hzero⟩ := h 1 (by norm_num)
  let z : V 1 := fun _ => 1
  have hmu : H.mu z = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    have hsk := congrFun (congrFun (H.skew z) 0) 0
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.zero_apply] at hsk ⊢
    change H.mu z 0 0 = 0
    linarith
  have hz0 : z = 0 := (hzero z).mp hmu
  have h10 : (1 : ℂ) = 0 := congrFun hz0 0
  norm_num at h10
