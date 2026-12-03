import OMAStatements.S_mo_364992

theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hp : 0 < 1 - d ^ 2 / 4 := by nlinarith [mul_pos (sub_pos.mpr hd') (show 0 < 2 + d by linarith)]
  have hs := Real.sq_sqrt hp.le
  refine ⟨Real.sqrt_pos.2 hp, ?_⟩
  constructor
  · rintro ⟨h₁, h₂⟩
    have hx : x = d / 2 := by
      have h : d * (d - 2 * x) = 0 := by linarith only [show d * (d - 2 * x) = (x-d)^2 + y^2 - (x^2+y^2) by ring, h₁, h₂]
      rcases mul_eq_zero.mp h with h | h
      · exact (hd.ne' h).elim
      · linarith
    refine ⟨hx, ?_⟩
    rw [hx] at h₁
    have hsq : y ^ 2 = Real.sqrt (1 - d ^ 2 / 4) ^ 2 := by nlinarith only [h₁, hs]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  · rintro ⟨rfl, hy | hy⟩ <;> rw [hy] <;> constructor <;> nlinarith only [hs]
