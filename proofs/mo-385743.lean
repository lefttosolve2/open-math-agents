import OMAStatements.S_mo_385743

open DihedralGroup in
theorem OMA.solution : type_of% @OMA.S_mo_385743.main := by
  intro m hm
  let φ : DihedralGroup 0 →* DihedralGroup 0 :=
    { toFun := fun g => match g with
          | r z => r (m * z)
          | sr z => sr (m * z)
      map_one' := by change r (m * 0) = 1; simp
      map_mul' := by
        intro a b
        cases a <;> cases b <;> simp [mul_add, mul_sub] }
  refine ⟨φ, ?_, fun _ => rfl, fun _ => rfl⟩
  intro a b h
  cases a <;> cases b <;> simp [φ] at h ⊢
  all_goals exact h.resolve_right hm
