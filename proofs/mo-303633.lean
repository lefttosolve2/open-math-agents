import OMAStatements.S_mo_303633
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_303633.main := by
  intro G _ _ f g
  have e : ∑ h : G, f (g * h) = ∑ h : G, f h :=
    Fintype.sum_bijective _ (Group.mulLeft_bijective g) _ _ (fun _ => rfl)
  have hc : (Fintype.card G : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, e]
  simp only [sub_self, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
