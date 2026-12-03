import OMAStatements.S_mo_337620

open OMA.S_mo_337620

theorem OMA.solution : type_of% @OMA.S_mo_337620.main := by
  intro V _ b d
  constructor
  · intro hd hb
    have h0 : transform b d d = 0 := by
      unfold transform
      rw [hb, neg_one_zsmul, add_neg_cancel]
    refine ⟨h0, fun hinj => ?_⟩
    have hzero : transform b d 0 = 0 := by
      unfold transform
      simp
    exact hd (hinj (h0.trans hzero.symm))
  · intro hb
    unfold transform
    rw [hb]
    have : (-2 : ℤ) • d = -(d + d) := by
      rw [show (-2 : ℤ) = -(1 + 1) by norm_num, neg_zsmul, add_zsmul, one_zsmul]
    rw [this]
    abel
