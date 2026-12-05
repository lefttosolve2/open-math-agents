import OMAStatements.S_mo_429424

namespace OMA.P_mo_429424

theorem solution : type_of% @OMA.S_mo_429424.main := by
  let S := {p : ℂ × ℂ // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 * p.2 + 1 ≠ 0}
  let T := {p : ℂ × ℂ // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1}
  refine ⟨{
    toFun := fun p => ⟨(p.1.1, p.1.1 * p.1.2 + 1), p.2.1, p.2.2.2, by
      intro h
      have h0 : p.1.1 * p.1.2 = 0 := by linear_combination h
      exact (mul_ne_zero p.2.1 p.2.2.1) h0⟩
    invFun := fun q => ⟨(q.1.1, (q.1.2 - 1) / q.1.1), q.2.1,
      div_ne_zero (sub_ne_zero.mpr q.2.2.2) q.2.1, by
        rw [mul_div_cancel₀ _ q.2.1, sub_add_cancel]
        exact q.2.2.1⟩
    left_inv := fun p => by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · dsimp only
        rw [add_sub_cancel_right, mul_div_cancel_left₀ _ p.2.1]
    right_inv := fun q => by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · dsimp only
        rw [mul_div_cancel₀ _ q.2.1, sub_add_cancel]
  }, fun _ => rfl⟩

end OMA.P_mo_429424

theorem OMA.solution : type_of% @OMA.S_mo_429424.main :=
  OMA.P_mo_429424.solution
