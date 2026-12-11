import OMAStatements.S_mo_356183
import Mathlib.Tactic

namespace OMA.P_mo_356183

open OMA.S_mo_356183

lemma main_proof : type_of% @OMA.S_mo_356183.main := by
  intro c₁ c₂ u v _ hc _ _
  unfold objective
  have hu : 0 < Real.exp u := Real.exp_pos u
  have hv : 0 < Real.exp v := Real.exp_pos v
  have hv1 : 0 < Real.exp (v + 1) := Real.exp_pos (v + 1)
  have hlt : Real.exp v < Real.exp (v + 1) := Real.exp_lt_exp.mpr (by linarith)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hpos : 0 < (c₂ - c₁) * Real.exp u * (Real.exp (v + 1) - Real.exp v) :=
    mul_pos (mul_pos (sub_pos.mpr hc) hu) (sub_pos.mpr hlt)
  linarith

end OMA.P_mo_356183

theorem OMA.solution : type_of% @OMA.S_mo_356183.main :=
  OMA.P_mo_356183.main_proof
