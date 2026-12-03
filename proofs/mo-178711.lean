import OMAStatements.S_mo_178711

open OMA.S_mo_178711

private theorem singletons_constant {N : ℕ} (x y : Fin N → ℝ) :
    value N 1 x = value N 1 y := by
  classical
  unfold value
  apply Finset.sum_congr rfl
  intro S hS
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
  simp [Finset.filter_singleton]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178711.main) := by
  classical
  intro h
  let x : Fin 2 → ℝ := ![0, 1]
  have hfeas : admissible 2 x := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num [x] at *
    · intro i
      fin_cases i <;> norm_num [x]
  have hinj : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [x] at *
  have hcard := h 2 1 (by decide) (by decide) x hfeas (fun y _ => (singletons_constant y x).le)
  rw [Finset.card_image_of_injective _ hinj] at hcard
  norm_num at hcard
