import OMAStatements.S_mo_311826

namespace OMA.P_mo_311826

theorem solution : type_of% @OMA.S_mo_311826.main := by
  intro G _ _ f hf g
  have h1 : f 1 = 0 := by
    have := hf 1 1
    simp only [mul_one] at this
    omega
  have hpow : ∀ k : ℕ, f (g ^ k) = (k : ℤ) * f g := by
    intro k
    induction k with
    | zero => simp [h1]
    | succ k ih =>
      rw [pow_succ, hf, ih]
      push_cast
      ring
  have hord : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
  have h0 : (orderOf g : ℤ) * f g = 0 := by
    rw [← hpow, pow_orderOf_eq_one, h1]
  have hne : (orderOf g : ℤ) ≠ 0 := by omega
  exact (mul_eq_zero.mp h0).resolve_left hne

end OMA.P_mo_311826

theorem OMA.solution : type_of% @OMA.S_mo_311826.main :=
  OMA.P_mo_311826.solution
