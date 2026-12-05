import OMAStatements.S_mo_57081

theorem OMA.solution : type_of% @OMA.S_mo_57081.main := by
  intro G inst u target ht
  let v := target*u⁻¹
  have hv : Commute v u := ht.mul_left (Commute.refl u).inv_left
  refine ⟨v, hv, ?_⟩
  calc
    v^2*u*v⁻¹ = v*(v*u)*v⁻¹ := by simp [pow_two, mul_assoc]
    _ = v*(u*v)*v⁻¹ := by rw [hv.eq]
    _ = v*u := by group
    _ = target := by dsimp [v]; group