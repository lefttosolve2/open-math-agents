import OMAStatements.S_mo_180380

theorem OMA.solution : type_of% @OMA.S_mo_180380.main := by
  intro a T o
  refine ⟨?_, by simp, by simp, ?_⟩
  · intro ε t
    have hpoly := ((((hasDerivAt_id t).pow 2).const_mul T).div_const 2).sub (((hasDerivAt_id t).pow 3).div_const 3)
    have hd := (((hasDerivAt_id t).const_mul a).add (hpoly.const_mul ε)).exp
    apply hd.congr_deriv
    simp [id, Pi.add_apply, Pi.sub_apply, Pi.mul_apply] <;> ring
  · have hd := (((hasDerivAt_const (0:ℝ) (a*T)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (T*T^2/2-T^3/3))).exp).const_mul o
    apply hd.congr_deriv
    simp [id, Pi.add_apply, Pi.sub_apply, Pi.mul_apply] <;> ring
