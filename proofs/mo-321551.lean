import OMAStatements.S_mo_321551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321551.main := by
  intro L _ ρ hmono hρ x y z hxz
  have hAB : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
    le_inf (sup_le_sup_left inf_le_left x) (sup_le hxz inf_le_right)
  have e1 : x ⊓ (y ⊓ z) = x ⊓ y :=
    le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hxz)))
  have e2 : (x ⊔ y) ⊔ z = y ⊔ z :=
    le_antisymm (sup_le (sup_le (hxz.trans le_sup_right) le_sup_left) le_sup_right)
      (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  have h1 := hρ x (y ⊓ z)
  have h2 := hρ (x ⊔ y) z
  have h3 := hρ x y
  have h4 := hρ y z
  rw [e1] at h1
  rw [e2] at h2
  have heq : ρ (x ⊔ (y ⊓ z)) = ρ ((x ⊔ y) ⊓ z) := by linarith
  by_contra hne
  exact (hmono (lt_of_le_of_ne hAB hne)).ne heq
