import OMAStatements.S_mo_324638
theorem OMA.solution : type_of% @OMA.S_mo_324638.main := by
  intro E _ _ g h ξ η g0 h0 inv dg dh z
  have constant : HasDerivAt (g * h) (0 : E) 0 := by
    rw [show g * h = fun _ => (1 : E) from funext inv]
    exact hasDerivAt_const _ _
  have sum := (dg.mul dh).unique constant
  simp only [g0, h0, mul_one, one_mul] at sum
  have e : η = -ξ := eq_neg_of_add_eq_zero_left (by rw [add_comm, sum])
  subst η
  have r : HasDerivAt (fun t => h t * z * g t) (z * ξ - ξ * z) 0 := by
    have d := (dh.mul_const z).mul dg
    rw [g0, h0, one_mul, mul_one, neg_mul, neg_add_eq_sub] at d
    exact d
  have l : HasDerivAt (fun t => g t * z * h t) (ξ * z - z * ξ) 0 := by
    have d := (dg.mul_const z).mul dh
    rw [g0, h0, one_mul, mul_one, mul_neg, ← sub_eq_add_neg] at d
    exact d
  refine ⟨r, l, ?_, ?_, ?_⟩
  · rw [r.deriv, zero_sub, neg_sub]
  · rw [l.deriv, zero_sub, neg_sub, neg_mul, mul_neg, neg_sub_neg]
  · intro c hc
    rw [mul_add, add_mul, hc z, add_sub_add_right_eq_sub]
