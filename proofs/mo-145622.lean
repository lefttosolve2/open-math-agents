import OMAStatements.S_mo_145622

open Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_145622.main := by
  intro n A B block _ _ _ _ _
  dsimp only
  intro s _
  let P : Matrix (Fin n) (Fin n) ℝ[X] := fun i j => X * C (A i j) + C (B i j)
  let e := Polynomial.evalRingHom s
  have he : e.mapMatrix P = s • A + B := by
    ext i j
    change (X * C (A i j) + C (B i j)).eval s = s * A i j + B i j
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C]
  have hd : P.det.eval s = (s • A + B).det := (e.map_det P).trans (congrArg det he)
  have ha := (e.map_adjugate P).trans (congrArg adjugate he)
  change (IsUnit (s • A + B) ↔ P.det.eval s ≠ 0) ∧ _
  constructor
  · rw [hd, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  · intro _ i j
    change _ = (P.adjugate i j).eval s / P.det.eval s
    have hij : (P.adjugate i j).eval s = (s • A + B).adjugate i j := congrFun (congrFun ha i) j
    rw [hd, hij, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul,
      div_eq_mul_inv, mul_comm]
