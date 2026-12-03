import OMAStatements.S_mo_397280

namespace OMA.P_mo_397280

theorem solution : type_of% @OMA.S_mo_397280.main := by
  intro θ x hrec n
  induction n with
  | zero =>
    constructor <;> norm_num
  | succ k ih =>
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (θ k + x k / 2)) ^ 2 := sq_nonneg _
    have hsin_le : Real.sin (Real.pi * (θ k + x k / 2)) ^ 2 ≤ 1 := by
      have h := Real.sin_sq_add_cos_sq (Real.pi * (θ k + x k / 2))
      nlinarith [sq_nonneg (Real.cos (Real.pi * (θ k + x k / 2)))]
    rw [hrec k, pow_succ]
    constructor <;> linarith [ih.1, ih.2]

end OMA.P_mo_397280

theorem OMA.solution : type_of% @OMA.S_mo_397280.main :=
  OMA.P_mo_397280.solution
