import OMAStatements.S_mo_338238

open OMA.S_mo_338238

theorem OMA.solution : type_of% @OMA.S_mo_338238.main := by
  intro r v hpos hlt
  have ha : 0 < r ^ 2 - v.1 ^ 2 - v.2 ^ 2 := by linarith
  have hnorm : (f r v).1 ^ 2 + (f r v).2 ^ 2 = r ^ 2 - v.1 ^ 2 - v.2 ^ 2 := by
    calc (f r v).1 ^ 2 + (f r v).2 ^ 2
        = (Real.sqrt (r ^ 2 - v.1 ^ 2 - v.2 ^ 2) / Real.sqrt (v.1 ^ 2 + v.2 ^ 2)) ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by
          dsimp only [f]; ring
      _ = (r ^ 2 - v.1 ^ 2 - v.2 ^ 2) / (v.1 ^ 2 + v.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
          rw [div_pow, Real.sq_sqrt hpos.le, Real.sq_sqrt ha.le]
      _ = r ^ 2 - v.1 ^ 2 - v.2 ^ 2 := div_mul_cancel₀ _ hpos.ne'
  have hff : f r (f r v) =
      (Real.sqrt (r ^ 2 - (f r v).1 ^ 2 - (f r v).2 ^ 2) / Real.sqrt ((f r v).1 ^ 2 + (f r v).2 ^ 2) * -(f r v).2,
       Real.sqrt (r ^ 2 - (f r v).1 ^ 2 - (f r v).2 ^ 2) / Real.sqrt ((f r v).1 ^ 2 + (f r v).2 ^ 2) * (f r v).1) := rfl
  refine ⟨by dsimp only [f]; ring, by linarith, ?_⟩
  rw [hff, show r ^ 2 - (f r v).1 ^ 2 - (f r v).2 ^ 2 = v.1 ^ 2 + v.2 ^ 2 by linarith, hnorm]
  have hab : Real.sqrt (v.1 ^ 2 + v.2 ^ 2) / Real.sqrt (r ^ 2 - v.1 ^ 2 - v.2 ^ 2) *
      (Real.sqrt (r ^ 2 - v.1 ^ 2 - v.2 ^ 2) / Real.sqrt (v.1 ^ 2 + v.2 ^ 2)) = 1 := by
    rw [div_mul_div_cancel₀ (Real.sqrt_ne_zero'.mpr ha), div_self (Real.sqrt_ne_zero'.mpr hpos)]
  dsimp only [f]
  exact Prod.ext (by linear_combination -v.1 * hab) (by linear_combination -v.2 * hab)
