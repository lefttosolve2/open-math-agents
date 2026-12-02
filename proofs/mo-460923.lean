import OMAStatements.S_mo_460923

open OMA.S_mo_460923 Matrix Polynomial

private lemma diagonal_distance_terms (a b : ℝ) :
    ((diagonal ![a,b]).charpoly.roots.map (fun t => (Real.log t)^2)).sum =
      (Real.log a)^2 + (Real.log b)^2 := by
  rw [charpoly_diagonal,Fin.prod_univ_two]
  simp [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460923.main) := by
  intro h
  let A : Mat 2 := !![0,-2;1/2,0]
  let M : Mat 2 := diagonal ![2,1/2]
  have ha : A.det = 1 := by norm_num [A,det_fin_two]
  have hm : M.det = 1 := by norm_num [M,det_diagonal,Fin.prod_univ_two]
  have hp : M.PosDef := posDef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)
  have fixM : A*M*A.transpose = M := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,M,mul_apply,Fin.sum_univ_two,diagonal,vecHead,vecTail]
  have move : A * 1 * A.transpose = diagonal ![4,1/4] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,mul_apply,Fin.sum_univ_two,diagonal,vecHead,vecTail]
  have he := h 2 A M ha ⟨hp,hm⟩
  rw [fixM,move] at he
  unfold distance at he
  rw [inv_one,one_mul,M.nonsing_inv_mul (hm ▸ isUnit_one)] at he
  have hone : (1 : Mat 2) = diagonal ![1,1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [diagonal,one_apply]
  rw [hone,diagonal_distance_terms,diagonal_distance_terms] at he
  simp only [Real.log_one,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,Real.sqrt_zero,zero_div] at he
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hpos : 0 < Real.sqrt ((Real.log 4)^2+(Real.log (1/4))^2) := Real.sqrt_pos.2 (by positivity)
  linarith

