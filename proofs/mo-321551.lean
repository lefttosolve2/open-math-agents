import OMAStatements.S_mo_321551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321551.main := by
  intro L _ ρ hm hr x y z hx
  have hle : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
    le_inf (sup_le_sup_left inf_le_left _) (sup_le hx inf_le_right)
  by_contra hn
  have ht := hm (lt_of_le_of_ne hle hn)
  have ha := hr x (y ⊓ z)
  have hb := hr (x ⊔ y) z
  rw [← inf_assoc, inf_eq_left.mpr (le_trans inf_le_left hx)] at ha
  rw [sup_comm x y, sup_assoc, sup_eq_right.mpr hx] at hb
  rw [sup_comm y x] at hb
  linarith [hr x y, hr y z]
