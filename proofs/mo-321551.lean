import OMAStatements.S_mo_321551

theorem OMA.solution : type_of% @OMA.S_mo_321551.main := by
  intro L _ ρ hρ hmod x y z hxz
  have hle : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
    le_inf (sup_le_sup_left inf_le_left x) (sup_le hxz inf_le_right)
  have h1 := hmod x (y ⊓ z)
  have h2 := hmod (x ⊔ y) z
  have h3 := hmod x y
  have h4 := hmod y z
  have e1 : x ⊓ (y ⊓ z) = x ⊓ y := by
    rw [inf_comm y z, ← inf_assoc, inf_eq_left.mpr hxz]
  have e2 : x ⊔ y ⊔ z = y ⊔ z := by
    rw [sup_comm x y, sup_assoc, sup_eq_right.mpr hxz]
  rw [e1] at h1
  rw [e2] at h2
  have hr : ρ (x ⊔ (y ⊓ z)) = ρ ((x ⊔ y) ⊓ z) := by omega
  by_contra hne
  have hlt : x ⊔ (y ⊓ z) < (x ⊔ y) ⊓ z := lt_of_le_of_ne hle hne
  have := hρ hlt
  omega
