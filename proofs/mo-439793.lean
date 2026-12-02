import OMAStatements.S_mo_439793

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_439793.main := by
  rintro ⟨A, hA⟩
  have nz (i : Fin 4) : A.col i ≠ 0 := by
    let j : Fin 4 := i + 1
    have h : i ≠ j := by dsimp [j]; fin_cases i <;> decide
    simpa using (hA i j h).ne_zero (0 : Fin 2)
  have hinj : Function.Injective A.col := by
    intro i j he
    by_contra h
    have hlin := (hA i j h).injective
    exact (by decide : (0 : Fin 2) ≠ 1) (hlin (by simpa using he))
  have hns : ¬ Function.Surjective A.col := fun hh => by
    obtain ⟨i, hi⟩ := hh 0
    exact nz i hi
  have hc := Fintype.card_lt_of_injective_not_surjective A.col hinj hns
  simp [Fintype.card_fun] at hc
