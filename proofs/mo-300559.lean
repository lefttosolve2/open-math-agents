import OMAStatements.S_mo_300559

open OMA.S_mo_300559

theorem OMA.solution : type_of% @OMA.S_mo_300559.main := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![7, 2; 2, 7]
  let v : Fin 3 → Fin 2 → ℝ := ![![1/3, 2/3], ![1/2, 1/2], ![2/3, 1/3]]
  refine ⟨A, v, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · intro i j h
    have hv := congrFun h 0
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [v, id_eq] at hv)
  · intro j
    have h (a b lam : ℝ)
        (ha : 0 < a) (hb : 0 < b) (hs : a + b = 1) (hlam : 0 < lam)
        (h₀ : 7 * a^2 + 2 * b^2 = lam * a) (h₁ : 2 * a^2 + 7 * b^2 = lam * b) :
        IsNormalizedEigenvector A ![a,b] := by
      refine ⟨?_, by simpa [Fin.sum_univ_two] using hs, lam, hlam, ?_⟩
      · intro i
        fin_cases i
        · exact ha
        · exact hb
      · funext i
        fin_cases i
        · simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h₀
        · simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h₁
    fin_cases j
    · exact h (1/3) (2/3) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact h (1/2) (1/2) (9/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact h (2/3) (1/3) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
