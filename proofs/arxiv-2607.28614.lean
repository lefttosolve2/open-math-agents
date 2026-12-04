import OMAStatements.S_arxiv_2607_28614

open OMA.S_arxiv_2607_28614

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_28614.main := by
  intro p l t s hp _ ht hs x
  have hts : t+s ≠ 0 := by linarith
  have hd : t+s-(2*p-1)*t ≠ 0 := by nlinarith [hp.2]
  constructor
  · intro h
    have e₀ := congrFun h (0 : Fin 2)
    have e₁ := congrFun h (1 : Fin 2)
    simp [driftMatrix, driftOffset, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e₀ e₁
    have h₀ : x 0 = (2*l-1)*t*s/(t+s-(2*p-1)*t) := by
      apply (eq_div_iff hd).mpr
      field_simp [hts] at e₀
      linear_combination -e₀
    have h₁ : x 1 = (2*l-1)*s^2/(t+s-(2*p-1)*t) := by
      have e := (eq_div_iff hd).mp h₀
      apply (eq_div_iff hd).mpr
      field_simp [hts] at e₁
      apply mul_left_cancel₀ hts
      linear_combination (- (t+s-(2*p-1)*t))*e₁ + (2*p-1)*s*e
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
  · rintro rfl
    generalize hdD : t+s-(2*p-1)*t = D at hd ⊢
    funext i
    fin_cases i <;>
      simp [driftMatrix, driftOffset, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp [hts, hd] <;> rw [← hdD] <;> ring
