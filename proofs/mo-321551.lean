import OMAStatements.S_mo_321551

theorem OMA.solution : type_of% @OMA.S_mo_321551.main := by
  intro L _ ρ hρ hv x y z hxz
  have hle : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
    le_inf (sup_le le_sup_left (le_sup_of_le_right inf_le_left)) (sup_le hxz inf_le_right)
  have h1 := hv x (y ⊓ z)
  have h2 := hv (x ⊔ y) z
  have h3 := hv x y
  have h4 := hv y z
  have e1 : x ⊓ (y ⊓ z) = x ⊓ y := by
    rw [← inf_assoc]; exact inf_eq_left.mpr (inf_le_left.trans hxz)
  have e2 : (x ⊔ y) ⊔ z = y ⊔ z := by
    rw [sup_comm x y, sup_assoc, sup_eq_right.mpr hxz]
  rw [e1] at h1
  rw [e2] at h2
  have heq : ρ (x ⊔ (y ⊓ z)) = ρ ((x ⊔ y) ⊓ z) := by linarith
  by_contra hne
  have := hρ (lt_of_le_of_ne hle hne)
  omega
