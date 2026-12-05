import OMAStatements.S_mo_151573

open OMA.S_mo_151573

theorem OMA.solution : type_of% @OMA.S_mo_151573.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m ⟨hdiag, hoff⟩ hm
    have h01 := congrArg (fun A : M => A 0 1) hm
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ← hdiag] at h01
    have hprod : m 0 1 * (2 * m 0 0 - 1) = 0 := by
      nlinarith only [h01]
    have hb : m 0 1 = 0 := (mul_eq_zero.mp hprod).resolve_right (by omega)
    have h00 := congrArg (fun A : M => A 0 0) hm
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ← hoff, hb, zero_mul, add_zero] at h00
    have ha : m 0 0 * (m 0 0 - 1) = 0 := by nlinarith only [h00]
    rcases mul_eq_zero.mp ha with ha | ha
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← hdiag, ← hoff, ha, hb]
    · right
      have ha' : m 0 0 = 1 := by omega
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← hdiag, ← hoff, ha', hb]
  · rintro ⟨f, g, _, hg, hfg, _⟩
    have heq : (f * g) 0 0 = (f * g) 0 1 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hg 0 1, hg 1 0, hg 1 1]
    rw [hfg] at heq
    norm_num [Matrix.one_apply] at heq
  · refine ⟨!![1, 0; 0, 0], !![0, 0; 0, 1], by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, ?_, ?_⟩
    · intro h
      exact (by decide : (1 : ℤ) ≠ 0) h.1
    · intro h
      exact (by decide : (0 : ℤ) ≠ 1) h.1
