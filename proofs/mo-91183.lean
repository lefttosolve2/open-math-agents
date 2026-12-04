import OMAStatements.S_mo_91183

open OMA.S_mo_91183

theorem OMA.solution : type_of% @OMA.S_mo_91183.main := by
  let x : Fin 3 → ℝ × ℝ := ![(1,0),(Real.sqrt 3,1),(0,2)]
  let u : Fin 3 → ℝ := ![(1:ℝ)/2,Real.sqrt 3/2,0]
  let z : Fin 3 → ℝ := ![1,Real.sqrt 3,0]
  have hx : Function.Injective x := by
    intro i j h
    have e := congrArg Prod.snd h
    fin_cases i <;> fin_cases j <;> (first | rfl | norm_num [x] at e)
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hZ : loss (column x) z = 0 := by simp [loss, column, x, z, Fin.sum_univ_three]
  refine ⟨x,u,z,2,1,hx,by norm_num,?_,by norm_num,?_,hZ,?_⟩
  · norm_num [u, Fin.sum_univ_three, Fin.isValue, div_pow, h3] <;> rfl
  · intro i
    fin_cases i <;> norm_num [column,x,u]
  · rw [hZ]
    unfold loss
    have hp : (0:ℝ) < (column x 0 - (u 0 * Real.sqrt 2)*(u 0 * Real.sqrt 2))^2 := by
      norm_num [column,x,u, ← pow_two, mul_pow, h2]
    have he := Finset.single_le_sum (f := fun i : Fin 3 =>
      (column x i - (u i * Real.sqrt 2) * (u 0*Real.sqrt 2))^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
    exact hp.trans_le he
