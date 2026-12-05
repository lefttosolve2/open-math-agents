import OMAStatements.S_mo_219223
open OMA.S_mo_219223

theorem OMA.solution : type_of% @OMA.S_mo_219223.main := by
  intro ε hε
  constructor
  · intro x hx i j hij
    exact lt_trans hε (hx i j hij)
  · intro h
    let x : Fin 2 → ℝ := ![0, ε/2]
    have hx : x ∈ config 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [x, Real.dist_eq, abs_of_pos, abs_of_neg]
    have hx' := h hx 0 1 (by decide)
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq] at hx'
    have : |0 - ε / 2| = ε / 2 := by rw [abs_of_nonpos (by linarith)]; ring
    rw [this] at hx'
    linarith