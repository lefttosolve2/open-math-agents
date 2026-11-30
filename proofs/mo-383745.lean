import OMAStatements.S_mo_383745

-- Counterexample from the original Lean refutation, PR #13767 by @AkiRA-COM-FP.
open OMA.S_mo_383745 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383745.main) := by
  intro h
  obtain ⟨a, _, _, ha⟩ := h 3 (Matrix.of fun i j => if i = j then 1 else -(1/2))
    ⟨.ext fun i j => by simp [eq_comm], fun v => by
      simp [quadratic, Fin.sum_univ_three]
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0 - v 2), sq_nonneg (v 1 - v 2)]⟩ (by simp)
  have hp := Real.pi_pos
  have e : Real.arcsin (1/2) = Real.pi/6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith
  have hn := ha fun _ => 1
  norm_num [quadratic, entryArcsine, Fin.sum_univ_three, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Real.arcsin_neg, e] at hn
  linarith
