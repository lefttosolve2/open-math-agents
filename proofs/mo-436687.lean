import OMAStatements.S_mo_436687

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436687.main) := fun h => by
  obtain ⟨r, hr, a, b, hab, -⟩ := h ℚ 1 0 Nat.zero_lt_one (fun _ _ => 1) (fun _ j => j.elim0)
  obtain rfl := Nat.le_zero.mp hr
  simpa [Matrix.mul_apply] using congrFun (congrFun hab 0) 0
