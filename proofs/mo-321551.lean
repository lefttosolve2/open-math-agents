import OMAStatements.S_mo_321551
import Mathlib

-- a = x ⊔ (y ⊓ z) is below b = (x ⊔ y) ⊓ z. The valuation identity applied to the pairs
-- (x, y ⊓ z), (x ⊔ y, z), (x, y), (y, z), with x ⊓ (y ⊓ z) = x ⊓ y and (x ⊔ y) ⊔ z = y ⊔ z,
-- gives ρ a = ρ b; strict monotonicity then forces a = b.

theorem OMA.solution : type_of% @OMA.S_mo_321551.main := by
  intro L _ ρ hρ h x y z hxz
  have hab : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
    sup_le (le_inf le_sup_left hxz) (le_inf (inf_le_left.trans le_sup_right) inf_le_right)
  have e1 : x ⊓ (y ⊓ z) = x ⊓ y := by
    apply le_antisymm
    · exact le_inf inf_le_left (inf_le_right.trans inf_le_left)
    · exact le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hxz))
  have e2 : (x ⊔ y) ⊔ z = y ⊔ z := by
    apply le_antisymm
    · exact sup_le (sup_le (hxz.trans le_sup_right) le_sup_left) le_sup_right
    · exact sup_le (le_sup_right.trans le_sup_left) le_sup_right
  have E1 := h x (y ⊓ z)
  have E2 := h (x ⊔ y) z
  have E3 := h x y
  have E4 := h y z
  rw [e1] at E1
  rw [e2] at E2
  have hρeq : ρ (x ⊔ (y ⊓ z)) = ρ ((x ⊔ y) ⊓ z) := by linarith
  by_contra hne
  have hlt : x ⊔ (y ⊓ z) < (x ⊔ y) ⊓ z := lt_of_le_of_ne hab hne
  have := hρ hlt
  omega
