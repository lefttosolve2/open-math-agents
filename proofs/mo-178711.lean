import OMAStatements.S_mo_178711
open OMA.S_mo_178711
noncomputable section
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178711.main) := by
  intro h
  let x : Fin 2 → ℝ := ![0, 1]
  have hx : admissible 2 x := by
    constructor
    · rw [Fin.monotone_iff_le_succ]
      intro i
      fin_cases i
      norm_num [x]
    · intro i
      fin_cases i <;> norm_num [x]
  have hv (y : Fin 2 → ℝ) : value 2 1 y = 2 := by
    simp [value, Finset.powersetCard_one, Finset.filter_singleton]
  have hopt : ∀ y : Fin 2 → ℝ, admissible 2 y → value 2 1 y ≤ value 2 1 x := by
    intro y hy
    rw [hv, hv]
  have hh := h 2 1 (by norm_num) (by norm_num) x hx hopt
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hc : ((Finset.univ : Finset (Fin 2)).image x).card = 2 := by
    rw [hu]
    norm_num [x]
  rw [hc] at hh
  omega
