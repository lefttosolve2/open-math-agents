import OMAStatements.S_mo_186259

open OMA.S_mo_186259

theorem OMA.solution : type_of% @OMA.S_mo_186259.main := by
  have jp (a b x : ℝ) (h : 0 ≤ x) : jump a b x = a*x := by
    simp [jump, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  have jn (a b x : ℝ) (h : x ≤ 0) : jump a b x = b*x := by
    simp [jump, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  constructor
  · intro n M t
    have diag (u : ℝ) : jump t t u = t*u := by grind
    simp only [Resonant, diag, funext_iff, Pi.smul_apply, smul_eq_mul]
  · intro a b
    have coord : Resonant dirichlet a b ↔ ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧
        2*u-v = jump a b u ∧ 2*v-u = jump a b v := by
      constructor
      · rintro ⟨x, hx, he⟩
        refine ⟨x 0, x 1, ?_, ?_, ?_⟩
        · by_contra! h
          apply hx
          ext i
          fin_cases i <;> simp [h]
        · simpa [dirichlet, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
            using he 0
        · simpa [dirichlet, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg,
            add_comm] using he 1
      · rintro ⟨u,v,h,hu,hv⟩
        refine ⟨![u,v], ?_, ?_⟩
        · aesop
        · intro i
          fin_cases i
          · simpa [dirichlet, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using hu
          · simpa [dirichlet, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg,
              add_comm] using hv
    rw [coord]
    have same (c u v : ℝ) (hs : u+v ≠ 0) (hu : 2*u-v=c*u) (hv : 2*v-u=c*v) : c=1 := by grind
    have mixed (u v : ℝ) (hu : 0 ≤ u) (hv : v < 0)
        (h1 : 2*u-v = a*u) (h2 : 2*v-u=b*v) : 2<a ∧ (a-2)*(b-2)=1 := by
      have hpos : 0 < (a-2)*u := by nlinarith
      have hdet : ((a-2)*(b-2)-1)*u = 0 := by linear_combination -(b-2)*h1 + h2
      have hne : u ≠ 0 := by intro hz; simp [hz] at hpos
      exact ⟨by by_contra! h; exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu)) hpos,
        sub_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_right hne)⟩
    constructor
    · rintro ⟨u,v,hn,h1,h2⟩
      rcases le_or_gt 0 u with hu | hu <;> rcases le_or_gt 0 v with hv | hv
      · grind
      · grind
      · grind
      · grind
    · rintro (rfl | rfl | ⟨ha, hprod⟩)
      · exact ⟨1,1,Or.inl one_ne_zero, by norm_num [jump], by norm_num [jump]⟩
      · exact ⟨-1,-1,Or.inl (by norm_num), by norm_num [jump], by norm_num [jump]⟩
      · refine ⟨1,2-a,Or.inl one_ne_zero, ?_, ?_⟩
        · grind
        · grind
