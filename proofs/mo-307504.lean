import OMAStatements.S_mo_307504

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307504.main) := by
  intro h
  let x : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 0 else 1
  let y : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 1 else 0
  have hx : Function.Injective x := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; have he := congrFun e (0 : Fin 1); norm_num [x] at he)
  have hy : Function.Injective y := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; have he := congrFun e (0 : Fin 1); norm_num [y] at he)
  have hm : Function.Injective ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) :=
    h 2 1 (by decide) (by decide) hx hy
      (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  apply (show (0 : Fin 2) ≠ 1 by decide)
  apply hm
  funext k
  norm_num [x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
