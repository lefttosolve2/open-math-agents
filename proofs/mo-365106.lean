import OMAStatements.S_mo_365106

/-!
# Proof for MathOverflow 365106

Direct finite matrix verification of the nilpotency and commutativity relations for the
two explicit `4 × 4` rational matrices.
-/

theorem OMA.solution : type_of% @OMA.S_mo_365106.main := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Matrix.ext ?_
    simp [Fin.forall_fin_succ, pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero]
  · intro h
    have h30 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M (Fin.succ (Fin.succ (Fin.succ 0))) 0) h
    simp [pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero] at h30
  · refine Matrix.ext ?_
    simp [Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero]
  · refine Matrix.ext ?_
    simp [Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero]
  · refine Matrix.ext ?_
    simp [Fin.forall_fin_succ, pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero]
  · refine Matrix.ext ?_
    simp [Fin.forall_fin_succ, pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero]
