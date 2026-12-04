import OMAStatements.S_mo_429424

theorem OMA.solution : type_of% @OMA.S_mo_429424.main := by
  dsimp
  let S := {p : ℂ × ℂ // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1*p.2+1 ≠ 0}
  let T := {p : ℂ × ℂ // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1}
  let e : S ≃ T :=
    { toFun := fun p => ⟨(p.val.1, p.val.1*p.val.2+1), by
        refine ⟨p.property.1, p.property.2.2, ?_⟩
        intro h
        have hp := mul_ne_zero p.property.1 p.property.2.1
        apply hp
        change p.val.1*p.val.2+1=1 at h
        linear_combination h⟩
      invFun := fun q => ⟨(q.val.1,(q.val.2-1)/q.val.1), by
        refine ⟨q.property.1, div_ne_zero (sub_ne_zero.mpr q.property.2.2) q.property.1, ?_⟩
        have hh : q.val.1 * ((q.val.2-1)/q.val.1) + 1 = q.val.2 := by field_simp [q.property.1] <;> ring
        rw [hh]
        exact q.property.2.1⟩
      left_inv := by
        intro p
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · dsimp
          field_simp [p.property.1] <;> ring
      right_inv := by
        intro q
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · dsimp
          field_simp [q.property.1]
          <;> ring }
  exact ⟨e, by intro p; rfl⟩