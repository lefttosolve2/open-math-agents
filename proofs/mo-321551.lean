import OMAStatements.S_mo_321551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321551.main := by
  intro L _ ρ hρ hmod x y z hxz
  have hle : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
    le_inf (sup_le_sup_left inf_le_left _) (sup_le hxz inf_le_right)
  have e1 : x ⊓ (y ⊓ z) = x ⊓ y :=
    le_antisymm (le_inf inf_le_left (le_trans inf_le_right inf_le_left))
      (le_inf inf_le_left (le_inf inf_le_right (le_trans inf_le_left hxz)))
  have e2 : x ⊔ y ⊔ z = y ⊔ z :=
    le_antisymm (sup_le (sup_le (le_trans hxz le_sup_right) le_sup_left) le_sup_right)
      (sup_le (le_trans le_sup_right le_sup_left) le_sup_right)
  have h1 := hmod (x ⊔ y) z
  have h2 := hmod x (y ⊓ z)
  have h3 := hmod x y
  have h4 := hmod y z
  rw [e2] at h1
  rw [e1] at h2
  by_contra hne
  have := hρ (lt_of_le_of_ne hle hne)
  linarith
